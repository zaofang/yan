//! Recursive-descent parser for `.yir` text (spec 3.5), recovering at item boundaries (22.3).

use yan_diag::{Diagnostic, Span};

use crate::ast::*;
use crate::lexer::{Tok, Token, lex};

const ITEM_STARTS: [&str; 13] = [
    "fn", "gen", "record", "sum", "newtype", "trait", "impl", "const", "lazy", "test", "unsafe",
    "pub", "@",
];

struct Error {
    code: &'static str,
    at: usize,
    message: String,
}

type PResult<T> = Result<T, Error>;

const MAX_NESTING: usize = 32;

struct Parser<'a> {
    src: &'a str,
    toks: Vec<Token>,
    pos: usize,
    nesting: usize,
    square_end: Vec<Option<usize>>,
}

/// Parse one `.yir` file. Returns the module when the file parsed without errors.
pub fn parse(file: &str, src: &str) -> (Option<Module>, Vec<Diagnostic>) {
    let lexed = match lex(src) {
        Ok(l) => l,
        Err(e) => {
            let quote = &src[e.start..e.end.min(src.len())];
            return (
                None,
                vec![Diagnostic::error(e.code, file, e.span, quote, e.message)],
            );
        }
    };
    let mut p = Parser {
        src,
        square_end: square_ends(&lexed.tokens),
        toks: lexed.tokens,
        pos: 0,
        nesting: 0,
    };
    let mut diags = Vec::new();
    let path = match p.module_header() {
        Ok(path) => path,
        Err(e) => return (None, vec![p.diagnostic(file, "", e)]),
    };
    let module_name = path.join(".");
    let mut items = Vec::new();
    while !p.at_eof() {
        let start = p.pos;
        match p.item() {
            Ok(item) => items.push(item),
            Err(e) => {
                let item = p.item_name_from(start, &module_name);
                diags.push(p.diagnostic(file, &item, e));
                p.recover();
            }
        }
    }
    let module = diags.is_empty().then_some(Module {
        header: lexed.header,
        path,
        items,
    });
    (module, diags)
}

/// Parse `src` as one constant value (3.5 `ConstVal`), as a snapshot file holds one (R302).
pub fn parse_const(src: &str) -> Result<ConstVal, String> {
    let lexed = lex(src).map_err(|e| e.message)?;
    let mut p = Parser {
        src,
        square_end: square_ends(&lexed.tokens),
        toks: lexed.tokens,
        pos: 0,
        nesting: 0,
    };
    let v = p.const_val().map_err(|e| e.message)?;
    if !p.at_eof() {
        return Err(describe(p.peek()));
    }
    Ok(v)
}

/// Parse `src` as one type (3.5 `Type`), the text [`crate::type_text`] prints, so a pass that
/// holds a type as its text can read it back.
pub fn parse_type(src: &str) -> Result<Type, String> {
    let lexed = lex(src).map_err(|e| e.message)?;
    let mut p = Parser {
        src,
        square_end: square_ends(&lexed.tokens),
        toks: lexed.tokens,
        pos: 0,
        nesting: 0,
    };
    let t = p.fail_ty().map_err(|e| e.message)?;
    if !p.at_eof() {
        return Err(describe(p.peek()));
    }
    Ok(t)
}

// Match square brackets once so checking a call never parses its types speculatively.
fn square_ends(tokens: &[Token]) -> Vec<Option<usize>> {
    let mut ends = vec![None; tokens.len()];
    let mut open = Vec::new();
    for (i, token) in tokens.iter().enumerate() {
        match token.tok {
            Tok::Punct("[") => open.push(i),
            Tok::Punct("]") => {
                if let Some(start) = open.pop() {
                    ends[start] = Some(i + 1);
                }
            }
            _ => {}
        }
    }
    ends
}

fn describe(t: &Tok) -> String {
    match t {
        Tok::Name(n) => yan_diag::message("parse.quoted", &[("text", n)]),
        Tok::Int(s) | Tok::Float(s) => yan_diag::message("parse.tok_number", &[("text", s)]),
        Tok::Str(_) => yan_diag::message("parse.tok_string", &[]),
        Tok::Char(_) => yan_diag::message("parse.tok_character", &[]),
        Tok::Label(l) => yan_diag::message("parse.tok_label", &[("label", l)]),
        Tok::Punct(p) => yan_diag::message("parse.quoted", &[("text", p)]),
        Tok::Eof => yan_diag::message("parse.end_of_file", &[]),
    }
}

fn join_end(a: Span, b: Span) -> Span {
    Span {
        line: a.line,
        col: a.col,
        end_line: b.end_line,
        end_col: b.end_col,
    }
}

impl Parser<'_> {
    fn nested<T>(&mut self, f: impl FnOnce(&mut Self) -> PResult<T>) -> PResult<T> {
        if self.nesting >= MAX_NESTING {
            return Err(Error {
                code: "E100",
                at: self.pos,
                message: format!("Core syntax nesting exceeds the limit of {MAX_NESTING}"),
            });
        }
        self.nesting += 1;
        let result = f(self);
        self.nesting -= 1;
        result
    }

    fn diagnostic(&self, file: &str, item: &str, e: Error) -> Diagnostic {
        let t = &self.toks[e.at];
        Diagnostic::error(e.code, file, t.span, &self.src[t.start..t.end], e.message)
            .with_item(item)
    }

    fn item_name_from(&self, start: usize, module: &str) -> String {
        let name = self.toks[start..self.pos.max(start + 1)]
            .windows(2)
            .find_map(|w| match (&w[0].tok, &w[1].tok) {
                (Tok::Name(k), Tok::Name(n)) if ITEM_STARTS.contains(&k.as_str()) => {
                    Some(n.clone())
                }
                _ => None,
            });
        match name {
            Some(n) => format!("{module}.{n}"),
            None => module.to_owned(),
        }
    }

    /// Skip to the next token that starts an item in column 1.
    fn recover(&mut self) {
        self.bump();
        while !self.at_eof() {
            let t = &self.toks[self.pos];
            let starts = match &t.tok {
                Tok::Name(n) => ITEM_STARTS.contains(&n.as_str()),
                Tok::Punct(p) => *p == "@",
                _ => false,
            };
            if starts && t.span.col == 1 {
                return;
            }
            self.bump();
        }
    }

    fn peek(&self) -> &Tok {
        &self.toks[self.pos].tok
    }

    fn peek_at(&self, n: usize) -> &Tok {
        &self.toks[(self.pos + n).min(self.toks.len() - 1)].tok
    }

    fn at_eof(&self) -> bool {
        *self.peek() == Tok::Eof
    }

    fn bump(&mut self) -> Tok {
        let t = self.peek().clone();
        if self.pos < self.toks.len() - 1 {
            self.pos += 1;
        }
        t
    }

    fn span(&self) -> Span {
        self.toks[self.pos].span
    }

    fn prev_span(&self) -> Span {
        self.toks[self.pos.saturating_sub(1)].span
    }

    fn same_line(&self) -> bool {
        self.pos > 0 && self.span().line == self.prev_span().end_line
    }

    fn unexpected<T>(&self, expected: &str) -> PResult<T> {
        Err(Error {
            code: "E100",
            at: self.pos,
            message: yan_diag::message(
                "E100.unexpected",
                &[("found", &describe(self.peek())), ("wanted", expected)],
            ),
        })
    }

    fn is_punct(&self, p: &str) -> bool {
        matches!(self.peek(), Tok::Punct(q) if *q == p)
    }

    fn is_kw(&self, k: &str) -> bool {
        matches!(self.peek(), Tok::Name(n) if n == k)
    }

    fn eat_punct(&mut self, p: &str) -> bool {
        let hit = self.is_punct(p);
        if hit {
            self.bump();
        }
        hit
    }

    /// `pub`, or `pkg` where a name follows (RFC 0084 D3: soft outside this position).
    fn vis(&mut self) -> Vis {
        if self.eat_kw("pub") {
            Vis::Pub
        } else if self.is_kw("pkg") && matches!(self.peek_at(1), Tok::Name(_)) {
            self.bump();
            Vis::Pkg
        } else {
            Vis::Private
        }
    }

    fn eat_kw(&mut self, k: &str) -> bool {
        let hit = self.is_kw(k);
        if hit {
            self.bump();
        }
        hit
    }

    fn expect_punct(&mut self, p: &str) -> PResult<()> {
        if self.eat_punct(p) {
            Ok(())
        } else {
            self.unexpected(&yan_diag::message("parse.quoted", &[("text", p)]))
        }
    }

    fn expect_kw(&mut self, k: &str) -> PResult<()> {
        if self.eat_kw(k) {
            Ok(())
        } else {
            self.unexpected(&yan_diag::message("parse.quoted", &[("text", k)]))
        }
    }

    /// Expect the closer of the bracket opened at token `open`; at end of file that is E102.
    fn close(&mut self, p: &str, open: usize) -> PResult<()> {
        if self.at_eof() {
            let opener = describe(&self.toks[open].tok);
            return Err(Error {
                code: "E102",
                at: open,
                message: yan_diag::message("E102.opener", &[("opener", &opener)]),
            });
        }
        self.expect_punct(p)
    }

    fn name(&mut self) -> PResult<Name> {
        match self.peek() {
            Tok::Name(n) => {
                let n = n.clone();
                self.bump();
                Ok(n)
            }
            _ => self.unexpected(&yan_diag::message("parse.name", &[])),
        }
    }

    fn path(&mut self) -> PResult<Path> {
        let mut path = vec![self.name()?];
        while self.is_punct(".") && matches!(self.peek_at(1), Tok::Name(_)) {
            self.bump();
            path.push(self.name()?);
        }
        Ok(path)
    }

    /// A path where a record, sum or newtype name stands: a std copy's full path is one segment
    /// (`crate::std_copy::read`, #4200), as elaboration writes it.
    fn type_path(&mut self) -> PResult<Path> {
        Ok(crate::std_copy::read(self.path()?))
    }

    fn string(&mut self) -> PResult<String> {
        match self.peek() {
            Tok::Str(s) => {
                let s = s.clone();
                self.bump();
                Ok(s)
            }
            _ => self.unexpected(&yan_diag::message("parse.string", &[])),
        }
    }

    /// `panics kind ["text"]` after an `example` expression (RFC 0128 D1); `panics` is soft here.
    fn example_panics(&mut self) -> PResult<Option<ExamplePanics>> {
        if !self.eat_kw("panics") {
            return Ok(None);
        }
        let span = self.span();
        let kind = self.name()?;
        let message = match self.peek() {
            Tok::Str(_) => Some(self.string()?),
            _ => None,
        };
        Ok(Some(ExamplePanics {
            kind,
            span,
            message,
        }))
    }

    fn label(&mut self) -> PResult<Name> {
        match self.peek() {
            Tok::Label(l) => {
                let l = l.clone();
                self.bump();
                Ok(l)
            }
            _ => self.unexpected(&yan_diag::message("parse.label", &[])),
        }
    }

    /// `open item { sep item } close`, allowing an empty list.
    fn list<T>(
        &mut self,
        open: &str,
        close: &str,
        mut item: impl FnMut(&mut Self) -> PResult<T>,
    ) -> PResult<Vec<T>> {
        let at = self.pos;
        self.expect_punct(open)?;
        let mut out = Vec::new();
        if self.eat_punct(close) {
            return Ok(out);
        }
        loop {
            out.push(item(self)?);
            if !self.eat_punct(",") {
                break;
            }
        }
        self.close(close, at)?;
        Ok(out)
    }

    fn module_header(&mut self) -> PResult<Path> {
        self.expect_kw("module")?;
        self.path()
    }

    // ---- items ----

    fn item(&mut self) -> PResult<Item> {
        let start = self.span();
        let attrs = self.attrs()?;
        let vis = self.vis();
        let is_unsafe = self.eat_kw("unsafe");
        let kind = match self.peek() {
            Tok::Name(k) => k.clone(),
            _ => return self.unexpected(&yan_diag::message("parse.item", &[])),
        };
        let kind = match (kind.as_str(), vis != Vis::Private, is_unsafe) {
            ("fn", _, _) => {
                self.bump();
                ItemKind::Fn(self.fn_rest(vis, is_unsafe, true, false, None)?)
            }
            ("gen", _, false) => {
                self.bump();
                ItemKind::Gen(self.fn_rest(vis, false, true, true, None)?)
            }
            ("inst", _, _) if matches!(self.peek_at(1), Tok::Name(n) if n == "fn") => {
                self.bump();
                self.bump();
                let mut args = Vec::new();
                let def = self.fn_rest(vis, is_unsafe, true, false, Some(&mut args))?;
                ItemKind::Inst(Inst { args, def })
            }
            ("record", _, false) => {
                self.bump();
                let path = self.type_path()?;
                let tparams = self.tparams()?;
                let fields = self.list("{", "}", Self::field)?;
                ItemKind::Record(Record {
                    vis,
                    path,
                    tparams,
                    fields,
                })
            }
            ("sum", _, false) => {
                self.bump();
                let path = self.type_path()?;
                let tparams = self.tparams()?;
                let variants = self.list("{", "}", |p| {
                    let name = p.name()?;
                    let fields = if p.is_punct("{") {
                        Some(p.list("{", "}", Self::variant_field)?)
                    } else {
                        None
                    };
                    Ok(Variant { name, fields })
                })?;
                if variants.is_empty() {
                    return self.unexpected(&yan_diag::message("parse.variant", &[]));
                }
                ItemKind::Sum(Sum {
                    vis,
                    path,
                    tparams,
                    variants,
                })
            }
            ("newtype", _, false) => {
                self.bump();
                let path = self.type_path()?;
                let tparams = self.tparams()?;
                self.expect_punct("=")?;
                let ty = self.ty()?;
                let pred = if self.eat_kw("where") {
                    Some(self.expr()?)
                } else {
                    None
                };
                ItemKind::Newtype(Newtype {
                    vis,
                    path,
                    tparams,
                    ty,
                    pred,
                })
            }
            ("trait", _, _) => {
                self.bump();
                ItemKind::Trait(self.trait_rest(vis, is_unsafe)?)
            }
            ("impl", false, _) => {
                self.bump();
                ItemKind::Impl(self.impl_rest(is_unsafe)?)
            }
            ("const", _, false) => {
                self.bump();
                let path = self.path()?;
                self.expect_punct(":")?;
                let ty = self.ty()?;
                self.expect_punct("=")?;
                let value = self.const_val()?;
                ItemKind::Const(Const {
                    vis,
                    path,
                    ty,
                    value,
                })
            }
            ("lazy", _, false) => {
                self.bump();
                let path = self.path()?;
                self.expect_punct(":")?;
                let ty = self.ty()?;
                self.expect_punct("=")?;
                let init = self.path()?;
                ItemKind::Lazy(Lazy {
                    vis,
                    path,
                    ty,
                    init,
                })
            }
            ("test", false, false) => {
                self.bump();
                let path = self.path()?;
                let body = self.block()?;
                ItemKind::Test(Test { path, body })
            }
            ("extern", false, true) => {
                self.bump();
                ItemKind::Extern(self.extern_rest()?)
            }
            _ => return self.unexpected(&yan_diag::message("parse.item", &[])),
        };
        Ok(Item {
            attrs,
            kind,
            span: join_end(start, self.prev_span()),
        })
    }

    fn attrs(&mut self) -> PResult<Vec<Attr>> {
        let mut attrs = Vec::new();
        while self.eat_punct("@") {
            let name = self.name()?;
            let args = if self.is_punct("(") {
                Some(self.list("(", ")", Self::attr_arg)?)
            } else {
                None
            };
            attrs.push(Attr { name, args });
        }
        Ok(attrs)
    }

    fn attr_arg(&mut self) -> PResult<AttrArg> {
        let name =
            if matches!(self.peek(), Tok::Name(_)) && matches!(self.peek_at(1), Tok::Punct("=")) {
                let n = self.name()?;
                self.bump();
                Some(n)
            } else {
                None
            };
        Ok(AttrArg {
            name,
            value: self.const_val()?,
        })
    }

    /// After `fn` or `gen`. `item` false parses a trait signature: one-name path, optional body.
    fn fn_rest(
        &mut self,
        vis: Vis,
        is_unsafe: bool,
        item: bool,
        is_gen: bool,
        inst: Option<&mut Vec<TArg>>,
    ) -> PResult<FnDef> {
        let name_span = self.span();
        let path = if item {
            self.path()?
        } else {
            vec![self.name()?]
        };
        let tparams = match inst {
            Some(args) => {
                *args = self.targs()?;
                Vec::new()
            }
            None => self.tparams()?,
        };
        let params = self.list("(", ")", Self::param)?;
        self.expect_punct("->")?;
        let ret = self.ty()?;
        let from = self.from()?;
        let fail = if !is_gen && self.eat_kw("fail") {
            Some(self.fail_ty()?)
        } else {
            None
        };
        let mut contracts = Vec::new();
        loop {
            contracts.push(if self.eat_kw("requires") {
                Contract::Requires(self.expr()?)
            } else if self.eat_kw("ensures") {
                Contract::Ensures(self.expr()?)
            } else if self.eat_kw("decreases") {
                Contract::Decreases(self.exprs()?)
            } else if self.eat_kw("example") {
                let e = self.expr()?;
                Contract::Example(e, self.example_panics()?)
            } else if self.eat_kw("cost") {
                let (mut steps, mut alloc) = (None, None);
                loop {
                    let slot = if self.eat_kw("steps") {
                        &mut steps
                    } else if self.eat_kw("alloc") {
                        &mut alloc
                    } else {
                        return self.unexpected(&yan_diag::message("parse.steps_or_alloc", &[]));
                    };
                    self.expect_punct("<=")?;
                    *slot = Some(self.expr()?);
                    if !self.eat_punct(",") {
                        break;
                    }
                }
                Contract::Cost { steps, alloc }
            } else {
                break;
            });
        }
        let body = if item || self.is_punct("{") {
            Some(self.block()?)
        } else {
            None
        };
        Ok(FnDef {
            vis,
            is_unsafe,
            path,
            name_span,
            tparams,
            params,
            ret,
            from,
            fail,
            contracts,
            body,
        })
    }

    fn from(&mut self) -> PResult<Vec<Name>> {
        let mut out = Vec::new();
        if self.eat_kw("from") {
            out.push(self.name()?);
            while self.eat_punct(",") {
                out.push(self.name()?);
            }
        }
        Ok(out)
    }

    fn conv(&mut self) -> PResult<Conv> {
        let c = match self.peek() {
            Tok::Name(n) if n == "let" => Conv::Let,
            Tok::Name(n) if n == "inout" => Conv::Inout,
            Tok::Name(n) if n == "sink" => Conv::Sink,
            _ => return self.unexpected(&yan_diag::message("parse.let_inout_or_sink", &[])),
        };
        self.bump();
        Ok(c)
    }

    fn param(&mut self) -> PResult<Param> {
        if self.eat_kw("cap") {
            let name = self.name()?;
            self.expect_punct(":")?;
            return Ok(Param::Cap {
                name,
                ty: self.named()?,
            });
        }
        let comptime = self.eat_kw("comptime");
        let conv = self.conv()?;
        let name = self.name()?;
        self.expect_punct(":")?;
        Ok(Param::Value {
            comptime,
            conv,
            name,
            ty: self.ty()?,
        })
    }

    fn field(&mut self) -> PResult<Field> {
        let attrs = self.attrs()?;
        let vis = self.vis();
        let name = self.name()?;
        self.expect_punct(":")?;
        let ty = self.ty()?;
        let default = if self.eat_punct("=") {
            Some(self.const_val()?)
        } else {
            None
        };
        Ok(Field {
            attrs,
            vis,
            name,
            ty,
            default,
        })
    }

    /// A variant field takes no modifier: it has its sum's visibility (RFC 0103 D1.4).
    fn variant_field(&mut self) -> PResult<Field> {
        let attrs = self.attrs()?;
        let at = self.pos;
        if self.vis() != Vis::Private {
            self.pos = at;
            return self.unexpected(&yan_diag::message(
                "parse.field_name_variant_field_takes_no",
                &[],
            ));
        }
        Ok(Field {
            attrs,
            ..self.field()?
        })
    }

    fn tparams(&mut self) -> PResult<Vec<TParam>> {
        if !self.is_punct("[") {
            return Ok(Vec::new());
        }
        let ps = self.list("[", "]", |p| {
            let comptime = p.eat_kw("comptime");
            let name = p.name()?;
            p.expect_punct(":")?;
            let kind = match p.name()?.as_str() {
                "Type" => Kind::Type,
                "Nat" => Kind::Nat,
                "Dim" => Kind::Dim,
                _ => {
                    p.pos -= 1;
                    return p.unexpected(&yan_diag::message("parse.type_nat_or_dim", &[]));
                }
            };
            let mut bounds = Vec::new();
            if p.eat_kw("is") {
                bounds.push(p.named()?);
                while p.eat_punct("+") {
                    bounds.push(p.named()?);
                }
            }
            Ok(TParam {
                comptime,
                name,
                kind,
                bounds,
            })
        })?;
        if ps.is_empty() {
            return self.unexpected(&yan_diag::message("parse.type_parameter", &[]));
        }
        Ok(ps)
    }

    fn trait_rest(&mut self, vis: Vis, is_unsafe: bool) -> PResult<Trait> {
        let path = self.path()?;
        let tparams = self.tparams()?;
        let mut supers = Vec::new();
        if self.eat_kw("is") {
            supers.push(self.named()?);
            while self.eat_punct("+") {
                supers.push(self.named()?);
            }
        }
        let open = self.pos;
        self.expect_punct("{")?;
        let mut assoc = Vec::new();
        while self.eat_kw("type") {
            assoc.push(self.name()?);
        }
        let mut sigs = Vec::new();
        loop {
            let unsafe_sig = self.eat_kw("unsafe");
            if !self.eat_kw("fn") {
                if unsafe_sig {
                    return self.unexpected(&yan_diag::message("parse.fn", &[]));
                }
                break;
            }
            sigs.push(self.fn_rest(Vis::Private, unsafe_sig, false, false, None)?);
        }
        let derived = if self.eat_kw("derived") {
            let open = self.pos;
            self.expect_punct("{")?;
            let fns = self.methods()?;
            self.close("}", open)?;
            Some(fns)
        } else {
            None
        };
        self.close("}", open)?;
        Ok(Trait {
            is_unsafe,
            vis,
            path,
            tparams,
            supers,
            assoc,
            sigs,
            derived,
        })
    }

    /// The method definitions of an impl or of a trait's `derived` block.
    fn methods(&mut self) -> PResult<Vec<FnDef>> {
        let mut fns = Vec::new();
        loop {
            let vis = self.vis();
            let is_unsafe = self.eat_kw("unsafe");
            if !self.eat_kw("fn") {
                if vis != Vis::Private || is_unsafe {
                    return self.unexpected(&yan_diag::message("parse.fn", &[]));
                }
                return Ok(fns);
            }
            fns.push(self.fn_rest(vis, is_unsafe, true, false, None)?);
        }
    }

    fn impl_rest(&mut self, is_unsafe: bool) -> PResult<Impl> {
        let tparams = self.tparams()?;
        let trait_ = self.named()?;
        self.expect_kw("for")?;
        let for_ty = self.ty()?;
        let open = self.pos;
        self.expect_punct("{")?;
        let mut assoc = Vec::new();
        while self.eat_kw("type") {
            let n = self.name()?;
            self.expect_punct("=")?;
            assoc.push((n, self.ty()?));
        }
        let fns = self.methods()?;
        self.close("}", open)?;
        Ok(Impl {
            is_unsafe,
            tparams,
            trait_,
            for_ty,
            assoc,
            fns,
        })
    }

    fn extern_rest(&mut self) -> PResult<Extern> {
        let abi = self.string()?;
        self.expect_kw("lib")?;
        let lib = self.name()?;
        let link = if self.eat_kw("link") {
            Some(self.string()?)
        } else {
            None
        };
        let open = self.pos;
        self.expect_punct("{")?;
        let mut items = Vec::new();
        while !self.is_punct("}") && !self.at_eof() {
            items.push(self.xitem()?);
        }
        self.close("}", open)?;
        Ok(Extern {
            abi,
            lib,
            link,
            items,
        })
    }

    fn xitem(&mut self) -> PResult<XItem> {
        if self.eat_kw("type") {
            let name = self.name()?;
            self.expect_kw("drop")?;
            return Ok(XItem::Type {
                name,
                drop: self.path()?,
            });
        }
        let attrs = self.attrs()?;
        let safe = if self.eat_kw("safe") {
            true
        } else if self.eat_kw("unsafe") {
            false
        } else {
            return self.unexpected(&yan_diag::message("parse.safe_unsafe_or_type", &[]));
        };
        if self.eat_kw("static") {
            if !attrs.is_empty() {
                return self.unexpected(&yan_diag::message(
                    "parse.fn_attributes_on_extern_statics_are",
                    &[],
                ));
            }
            let name = self.name()?;
            self.expect_punct(":")?;
            return Ok(XItem::Static {
                safe,
                name,
                ty: self.ty()?,
            });
        }
        self.expect_kw("fn")?;
        let name = self.name()?;
        let open = self.pos;
        self.expect_punct("(")?;
        let mut params = Vec::new();
        let mut variadic = false;
        if !self.is_punct(")") {
            loop {
                if self.eat_punct("...") {
                    variadic = true;
                    break;
                }
                let name = self.name()?;
                self.expect_punct(":")?;
                params.push(if self.is_kw("scoped") || self.is_kw("escaping") {
                    let escaping = self.is_kw("escaping");
                    self.bump();
                    self.expect_kw("Fn")?;
                    XParam::Callback {
                        name,
                        escaping,
                        ty: self.fn_type()?,
                    }
                } else {
                    let ty = self.ty()?;
                    if self.eat_punct("=") {
                        self.xcount(name, ty)?
                    } else {
                        XParam::Value { name, ty }
                    }
                });
                if !self.eat_punct(",") {
                    break;
                }
            }
        }
        self.close(")", open)?;
        self.expect_punct("->")?;
        let ret = self.ty()?;
        let from = self.from()?;
        let uses_none =
            self.is_kw("uses") && matches!(self.peek_at(1), Tok::Name(n) if n == "none");
        if uses_none {
            self.bump();
            self.bump();
        }
        let nonblocking = self.eat_kw("nonblocking");
        Ok(XItem::Fn {
            attrs,
            safe,
            name,
            params,
            variadic,
            ret,
            from,
            uses_none,
            nonblocking,
        })
    }

    /// After `name: T =` in an extern item: `len(v, ...)`, the views the count is bound to (12.5).
    fn xcount(&mut self, name: Name, ty: Type) -> PResult<XParam> {
        self.expect_kw("len")?;
        let open = self.pos;
        self.expect_punct("(")?;
        let mut views = vec![self.name()?];
        while self.eat_punct(",") {
            views.push(self.name()?);
        }
        self.close(")", open)?;
        Ok(XParam::Count { name, ty, views })
    }

    // ---- types ----

    fn named(&mut self) -> PResult<Named> {
        let path = self.path()?;
        let args = if self.is_punct("[") {
            self.targs()?
        } else {
            Vec::new()
        };
        Ok(Named { path, args })
    }

    fn targs(&mut self) -> PResult<Vec<TArg>> {
        let args = self.list("[", "]", |p| match p.peek() {
            Tok::Int(n) => {
                let n = n.clone();
                p.bump();
                Ok(TArg::Nat(n))
            }
            _ => Ok(TArg::Type(p.fail_ty()?)),
        })?;
        if args.is_empty() {
            return self.unexpected(&yan_diag::message("parse.type_argument", &[]));
        }
        Ok(args)
    }

    fn ty(&mut self) -> PResult<Type> {
        self.nested(Self::ty_inner)
    }

    fn ty_inner(&mut self) -> PResult<Type> {
        let next_is_paren = matches!(self.peek_at(1), Tok::Punct("("));
        if self.is_kw("Tuple") && next_is_paren {
            self.bump();
            return Ok(Type::Tuple(self.list("(", ")", Self::ty)?));
        }
        if self.is_kw("Fn") && next_is_paren {
            self.bump();
            return Ok(Type::Fn(self.fn_type()?));
        }
        // `par`, `once` or `par once` before `Fn` (R436, R815).
        let par = self.is_kw("par")
            && matches!(self.peek_at(1), Tok::Name(n) if n == "Fn" || n == "once");
        let at = usize::from(par);
        if matches!(self.peek_at(at), Tok::Name(n) if n == "once")
            && matches!(self.peek_at(at + 1), Tok::Name(n) if n == "Fn")
        {
            for _ in 0..at + 2 {
                self.bump();
            }
            return Ok(Type::Fn(FnType {
                par,
                once: true,
                ..self.fn_type()?
            }));
        }
        if par {
            self.bump();
            self.bump();
            return Ok(Type::Fn(FnType {
                par: true,
                ..self.fn_type()?
            }));
        }
        if self.eat_kw("dyn") {
            return Ok(Type::Dyn(self.named()?));
        }
        if self.is_punct("{") {
            let open = self.pos;
            self.bump();
            let name = self.name()?;
            self.expect_punct(":")?;
            let ty = Box::new(self.ty()?);
            self.expect_punct("|")?;
            let pred = self.expr()?;
            self.close("}", open)?;
            return Ok(Type::Refined { name, ty, pred });
        }
        if !matches!(self.peek(), Tok::Name(_)) {
            return self.unexpected(&yan_diag::message("parse.type", &[]));
        }
        let Named { path, args } = self.named()?;
        Ok(Type::Named(Named {
            path: crate::std_copy::read(path),
            args,
        }))
    }

    fn fail_ty(&mut self) -> PResult<Type> {
        let first = self.ty()?;
        if !self.is_punct("|") {
            return Ok(first);
        }
        let mut alts = vec![first];
        while self.eat_punct("|") {
            alts.push(self.ty()?);
        }
        Ok(Type::Union(alts))
    }

    /// After `Fn`.
    fn fn_type(&mut self) -> PResult<FnType> {
        let params = self.list("(", ")", |p| Ok((p.conv()?, p.ty()?)))?;
        self.expect_punct("->")?;
        let ret = Box::new(self.ty()?);
        let uses = self.uses()?;
        let fail = if self.eat_kw("fail") {
            Some(Box::new(self.fail_ty()?))
        } else {
            None
        };
        Ok(FnType {
            par: false,
            once: false,
            params,
            ret,
            uses,
            fail,
        })
    }

    // SPEC-Q: `uses a, b` inside a parameter or type-argument list is ambiguous with the list's
    // own commas. Assumed: a comma continues the set unless the next name is followed by `:`
    // or is not a plain name.
    fn uses(&mut self) -> PResult<Option<CapSet>> {
        if !self.eat_kw("uses") {
            return Ok(None);
        }
        if self.eat_kw("none") {
            return Ok(Some(CapSet::None));
        }
        let mut names = vec![self.name()?];
        while self.is_punct(",")
            && matches!(self.peek_at(1), Tok::Name(_))
            && !matches!(self.peek_at(2), Tok::Punct(":" | "[" | "."))
        {
            self.bump();
            names.push(self.name()?);
        }
        Ok(Some(CapSet::Names(names)))
    }

    // ---- statements ----

    fn block(&mut self) -> PResult<Block> {
        self.nested(Self::block_inner)
    }

    fn block_inner(&mut self) -> PResult<Block> {
        let open = self.pos;
        self.expect_punct("{")?;
        let mut stmts = Vec::new();
        while !self.is_punct("}") && !self.at_eof() {
            stmts.push(self.stmt()?);
        }
        self.close("}", open)?;
        Ok(Block { stmts })
    }

    fn stmt(&mut self) -> PResult<Stmt> {
        let start = self.span();
        let kind = self.stmt_kind()?;
        Ok(Stmt {
            kind,
            span: join_end(start, self.prev_span()),
        })
    }

    fn stmt_kind(&mut self) -> PResult<StmtKind> {
        let kw = match self.peek() {
            Tok::Name(n) => n.clone(),
            _ => String::new(),
        };
        let next = self.peek_at(1).clone();
        let next_is = |p: &str| matches!(&next, Tok::Punct(q) if *q == p);
        Ok(match kw.as_str() {
            "let" | "var" => {
                self.bump();
                let pat_span = self.span();
                let pat = self.pat()?;
                self.expect_punct(":")?;
                let ty = self.ty()?;
                self.expect_punct("=")?;
                let start = self.span();
                let rhs = self.rhs()?;
                StmtKind::Let {
                    mutable: kw == "var",
                    pat,
                    pat_span,
                    ty,
                    rhs,
                    rhs_span: join_end(start, self.prev_span()),
                }
            }
            "if" => {
                self.bump();
                let cond = self.atom()?;
                let then = self.block()?;
                let els = if self.eat_kw("else") {
                    Some(self.block()?)
                } else {
                    None
                };
                StmtKind::If { cond, then, els }
            }
            "match" => {
                self.bump();
                let scrutinee = self.atom()?;
                let open = self.pos;
                self.expect_punct("{")?;
                let mut arms = Vec::new();
                while !self.is_punct("}") && !self.at_eof() {
                    let pat = self.pat()?;
                    self.expect_punct("=>")?;
                    arms.push((pat, self.block()?));
                }
                self.close("}", open)?;
                StmtKind::Match { scrutinee, arms }
            }
            "loop" => {
                self.bump();
                let label = self.label()?;
                let mut invariants = Vec::new();
                while self.eat_kw("invariant") {
                    invariants.push(self.expr()?);
                }
                let decreases = if self.eat_kw("decreases") {
                    self.exprs()?
                } else {
                    Vec::new()
                };
                StmtKind::Loop {
                    label,
                    invariants,
                    decreases,
                    body: self.block()?,
                }
            }
            "break" => {
                self.bump();
                let label = self.label()?;
                let has_value = self.same_line()
                    && matches!(
                        self.peek(),
                        Tok::Name(_)
                            | Tok::Int(_)
                            | Tok::Float(_)
                            | Tok::Str(_)
                            | Tok::Char(_)
                            | Tok::Punct("(")
                    );
                let value = if has_value { Some(self.atom()?) } else { None };
                StmtKind::Break { label, value }
            }
            "continue" => {
                self.bump();
                StmtKind::Continue {
                    label: self.label()?,
                }
            }
            "jp" => {
                self.bump();
                let name = self.name()?;
                let params = self.list("(", ")", Self::param)?;
                StmtKind::Jp {
                    name,
                    params,
                    body: self.block()?,
                }
            }
            "jump" => {
                self.bump();
                let name = self.name()?;
                StmtKind::Jump {
                    name,
                    args: self.list("(", ")", Self::atom)?,
                }
            }
            "ret" => {
                self.bump();
                StmtKind::Ret(self.atom()?)
            }
            "fail" => {
                self.bump();
                StmtKind::Fail(self.atom()?)
            }
            "yield" => {
                self.bump();
                StmtKind::Yield(self.atom()?)
            }
            "become" => {
                self.bump();
                StmtKind::Become(self.call()?)
            }
            kw @ ("deadline" | "shield") if !next_is("=") => {
                self.bump();
                let at = self.atom()?;
                StmtKind::Deadline {
                    at,
                    body: self.block()?,
                    shield: kw == "shield",
                }
            }
            "with" => {
                self.bump();
                let name = self.name()?;
                self.expect_punct("=")?;
                let dyn_ = self.eat_kw("dyn");
                let handler = self.atom()?;
                StmtKind::With {
                    name,
                    dyn_,
                    handler,
                    body: self.block()?,
                }
            }
            "par" if next_is("{") || matches!(&next, Tok::Name(n) if n == "concurrent") => {
                self.bump();
                let concurrent = self.eat_kw("concurrent");
                let open = self.pos;
                self.expect_punct("{")?;
                let mut blocks = Vec::new();
                while self.is_punct("{") {
                    blocks.push(self.block()?);
                }
                self.close("}", open)?;
                StmtKind::Par { concurrent, blocks }
            }
            "comptime" => {
                self.bump();
                if self.eat_kw("for") {
                    let name = self.name()?;
                    self.expect_punct(":")?;
                    let ty = self.ty()?;
                    self.expect_kw("in")?;
                    let iter = self.atom()?;
                    StmtKind::ComptimeFor {
                        name,
                        ty,
                        iter,
                        body: self.block()?,
                    }
                } else if self.eat_kw("if") {
                    let cond = self.atom()?;
                    let then = self.block()?;
                    let els = if self.eat_kw("else") {
                        Some(self.block()?)
                    } else {
                        None
                    };
                    StmtKind::ComptimeIf { cond, then, els }
                } else {
                    return self.unexpected(&yan_diag::message("parse.for_or_if", &[]));
                }
            }
            "assert" => {
                self.bump();
                StmtKind::Assert(self.expr()?)
            }
            "unreachable" => {
                self.bump();
                StmtKind::Unreachable
            }
            "unsafe" if next_is("{") => {
                self.bump();
                StmtKind::Unsafe(self.block()?)
            }
            "asm" if next_is("(") => {
                self.bump();
                let open = self.pos;
                self.bump();
                let template = self.string()?;
                let mut operands = Vec::new();
                while self.eat_punct(",") {
                    operands.push(self.asm_operand()?);
                }
                self.close(")", open)?;
                StmtKind::Asm { template, operands }
            }
            "drop" if matches!(next, Tok::Name(_)) => {
                self.bump();
                StmtKind::Drop(self.dropped()?)
            }
            "reuse" if matches!(next, Tok::Name(_)) => {
                self.bump();
                let name = self.name()?;
                self.expect_kw("as")?;
                StmtKind::Reuse {
                    name,
                    ctor: self.ctor()?,
                }
            }
            _ => {
                let rhs = self.rhs()?;
                let place = match &rhs {
                    Rhs::Proj(p) => Some(p.clone()),
                    Rhs::Atom(Atom::Name(n, sp)) => Some(Place {
                        root: n.clone(),
                        root_span: *sp,
                        projs: Vec::new(),
                    }),
                    _ => None,
                };
                let moved = match &place {
                    Some(_) if self.eat_kw("except") => self.parts()?,
                    _ => Vec::new(),
                };
                match place {
                    Some(place) if self.eat_punct("=") => {
                        let start = self.span();
                        let rhs = self.rhs()?;
                        StmtKind::Assign {
                            place,
                            moved,
                            rhs,
                            rhs_span: join_end(start, self.prev_span()),
                        }
                    }
                    _ => StmtKind::Rhs(rhs),
                }
            }
        })
    }

    fn asm_operand(&mut self) -> PResult<AsmOperand> {
        let dir = match self.peek() {
            Tok::Name(n) if n == "clobber_abi" => {
                self.bump();
                let open = self.pos;
                self.expect_punct("(")?;
                let s = self.string()?;
                self.close(")", open)?;
                return Ok(AsmOperand::ClobberAbi(s));
            }
            Tok::Name(n) if n == "options" => {
                self.bump();
                return Ok(AsmOperand::Options(self.list("(", ")", Self::name)?));
            }
            Tok::Name(n) if n == "in" => AsmDir::In,
            Tok::Name(n) if n == "out" => AsmDir::Out,
            Tok::Name(n) if n == "inout" => AsmDir::Inout,
            Tok::Name(n) if n == "lateout" => AsmDir::Lateout,
            _ => return self.unexpected(&yan_diag::message("parse.asm_operand", &[])),
        };
        self.bump();
        let open = self.pos;
        self.expect_punct("(")?;
        let reg = match self.peek() {
            Tok::Str(_) => AsmReg::Explicit(self.string()?),
            _ => AsmReg::Class(self.name()?),
        };
        self.close(")", open)?;
        Ok(AsmOperand::Reg {
            dir,
            reg,
            value: self.atom()?,
        })
    }

    fn rhs(&mut self) -> PResult<Rhs> {
        if self.eat_kw("try") {
            return Ok(Rhs::Try(self.call()?));
        }
        if self.eat_kw("copy") {
            return Ok(Rhs::Copy(self.place()?));
        }
        if self.eat_kw("move") {
            return Ok(Rhs::Move(self.place()?));
        }
        if self.eat_kw("dyn") {
            let copy = self.eat_kw("copy");
            if !copy {
                self.expect_kw("move")?;
            }
            return Ok(Rhs::Dyn {
                copy,
                place: self.place()?,
            });
        }
        if self.is_kw("widen")
            && matches!(self.peek_at(1), Tok::Name(n) if n == "copy" || n == "move")
        {
            self.bump();
            let copy = self.eat_kw("copy");
            if !copy {
                self.expect_kw("move")?;
            }
            return Ok(Rhs::Widen {
                copy,
                place: self.place()?,
            });
        }
        if self.is_kw("fn") && matches!(self.peek_at(1), Tok::Punct("[")) {
            self.bump();
            return Ok(Rhs::Closure(Box::new(self.closure_rest(false)?)));
        }
        // A closure literal marked `once` (R816).
        if self.is_kw("once")
            && matches!(self.peek_at(1), Tok::Name(n) if n == "fn")
            && matches!(self.peek_at(2), Tok::Punct("["))
        {
            self.bump();
            self.bump();
            return Ok(Rhs::Closure(Box::new(self.closure_rest(true)?)));
        }
        if self.is_punct("(") {
            let at = self.span();
            return Ok(match self.ctor_or_unit()? {
                None => Rhs::Atom(Atom::Lit(Literal::Unit, at)),
                Some(c) => Rhs::Ctor(c),
            });
        }
        if !matches!(self.peek(), Tok::Name(_)) || self.is_kw("true") || self.is_kw("false") {
            return Ok(Rhs::Atom(self.atom()?));
        }
        let start = self.pos;
        let span = self.span();
        let path = self.path()?;
        let targs = if self.is_punct("[") && (self.ahead("(") || self.ahead("{")) {
            self.targs()?
        } else {
            Vec::new()
        };
        if self.is_punct("(") {
            let args = self.list("(", ")", Self::arg)?;
            let call = Call {
                path,
                span,
                targs,
                args,
            };
            if self.eat_punct("?") {
                let via = if self.eat_kw("via") {
                    Some(self.path()?)
                } else {
                    None
                };
                let mut drops = Vec::new();
                if self.eat_kw("drop") {
                    drops.push(self.dropped()?);
                    while self.eat_punct(",") {
                        drops.push(self.dropped()?);
                    }
                }
                return Ok(Rhs::Propagate { call, via, drops });
            }
            return Ok(Rhs::Call(call));
        }
        if self.is_punct("{") {
            let fields = self.list("{", "}", |p| {
                let n = p.name()?;
                p.expect_punct(":")?;
                Ok((n, p.atom()?))
            })?;
            return Ok(Rhs::Ctor(Ctor::Named {
                path: crate::std_copy::read(path),
                targs,
                fields,
            }));
        }
        self.pos = start;
        let place = self.place()?;
        Ok(if place.projs.is_empty() {
            Rhs::Atom(Atom::Name(place.root, span))
        } else {
            Rhs::Proj(place)
        })
    }

    fn ahead(&self, punct: &str) -> bool {
        let i = if self.is_punct("[") {
            let Some(i) = self.square_end[self.pos] else {
                return false;
            };
            i
        } else {
            self.pos
        };
        matches!(&self.toks[i].tok, Tok::Punct(p) if *p == punct)
    }

    fn call(&mut self) -> PResult<Call> {
        let span = self.span();
        let path = self.path()?;
        self.call_rest(path, span)
    }

    fn call_rest(&mut self, path: Path, span: Span) -> PResult<Call> {
        let targs = if self.is_punct("[") {
            self.targs()?
        } else {
            Vec::new()
        };
        Ok(Call {
            path,
            span,
            targs,
            args: self.list("(", ")", Self::arg)?,
        })
    }

    fn arg(&mut self) -> PResult<Arg> {
        let span = self.span();
        if self.eat_kw("cap") {
            return Ok(Arg::Cap(self.name()?, span));
        }
        let conv = self.conv()?;
        if conv == Conv::Inout && matches!(self.peek(), Tok::Name(n) if n != "true" && n != "false")
        {
            let p = self.place()?;
            return Ok(if p.projs.is_empty() {
                Arg::Value(conv, Atom::Name(p.root, p.root_span), span)
            } else {
                Arg::Place(p, span)
            });
        }
        Ok(Arg::Value(conv, self.atom()?, span))
    }

    fn ctor(&mut self) -> PResult<Ctor> {
        if self.is_punct("(") {
            return match self.ctor_or_unit()? {
                Some(c) => Ok(c),
                None => {
                    self.pos -= 1;
                    self.unexpected(&yan_diag::message("parse.atom", &[]))
                }
            };
        }
        let path = self.type_path()?;
        let targs = if self.is_punct("[") {
            self.targs()?
        } else {
            Vec::new()
        };
        let fields = self.list("{", "}", |p| {
            let n = p.name()?;
            p.expect_punct(":")?;
            Ok((n, p.atom()?))
        })?;
        Ok(Ctor::Named {
            path,
            targs,
            fields,
        })
    }

    /// `()` is the unit literal; `(a, ...)` a tuple constructor.
    fn ctor_or_unit(&mut self) -> PResult<Option<Ctor>> {
        let atoms = self.list("(", ")", Self::atom)?;
        Ok((!atoms.is_empty()).then_some(Ctor::Tuple(atoms)))
    }

    fn place(&mut self) -> PResult<Place> {
        let root_span = self.span();
        let root = self.name()?;
        let mut projs = Vec::new();
        loop {
            if self.is_punct(".") && matches!(self.peek_at(1), Tok::Name(_)) {
                self.bump();
                let span = self.span();
                projs.push(Proj::Field(self.name()?, span));
            } else if self.is_punct("[") && self.same_line() {
                let open = self.pos;
                self.bump();
                let entry = matches!(self.peek_at(0), Tok::Name(n) if n == "key")
                    && !matches!(self.peek_at(1), Tok::Punct("]"));
                projs.push(if entry {
                    self.bump();
                    let k = self.atom()?;
                    self.expect_punct(":")?;
                    Proj::Entry(k, self.ty()?)
                } else {
                    Proj::Index(self.atom()?)
                });
                self.close("]", open)?;
            } else {
                return Ok(Place {
                    root,
                    root_span,
                    projs,
                });
            }
        }
    }

    /// `r`, or `r except (a.b, c if _q1)`.
    fn dropped(&mut self) -> PResult<Dropped> {
        let name = self.name()?;
        let except = self.eat_kw("except").then(|| self.parts()).transpose()?;
        let except = except.unwrap_or_default();
        Ok(Dropped { name, except })
    }

    /// `(a.b, c if _q1)`.
    fn parts(&mut self) -> PResult<Vec<Part>> {
        self.list("(", ")", |p| {
            let mut path = vec![p.name()?];
            while p.eat_punct(".") {
                path.push(p.name()?);
            }
            let flag = p.eat_kw("if").then(|| p.name()).transpose()?;
            Ok(Part { path, flag })
        })
    }

    /// After `fn`, or `once fn`.
    fn closure_rest(&mut self, once: bool) -> PResult<Closure> {
        let open = self.pos;
        self.expect_punct("[")?;
        let mut captures = Vec::new();
        while !self.is_punct("]") && !self.at_eof() {
            let span = self.span();
            captures.push((self.conv()?, self.name()?, span));
        }
        self.close("]", open)?;
        let params = self.list("(", ")", Self::param)?;
        self.expect_punct("->")?;
        let ret = self.ty()?;
        let uses = self.uses()?;
        let fail = if self.eat_kw("fail") {
            Some(self.fail_ty()?)
        } else {
            None
        };
        Ok(Closure {
            once,
            captures,
            params,
            ret,
            uses,
            fail,
            body: self.block()?,
        })
    }

    // ---- atoms, expressions, patterns, constants ----

    fn literal(&mut self) -> Option<Literal> {
        let lit = match self.peek() {
            Tok::Int(s) => Literal::Int(s.clone()),
            Tok::Float(s) => Literal::Float(s.clone()),
            Tok::Str(s) => Literal::Str(s.clone()),
            Tok::Char(c) => Literal::Char(*c),
            Tok::Name(n) if n == "true" => Literal::Bool(true),
            Tok::Name(n) if n == "false" => Literal::Bool(false),
            Tok::Punct("(") if matches!(self.peek_at(1), Tok::Punct(")")) => {
                self.bump();
                Literal::Unit
            }
            _ => return None,
        };
        self.bump();
        Some(lit)
    }

    fn atom(&mut self) -> PResult<Atom> {
        let span = self.span();
        if let Some(l) = self.literal() {
            return Ok(Atom::Lit(l, span));
        }
        match self.peek() {
            Tok::Name(_) => Ok(Atom::Name(self.name()?, span)),
            _ => self.unexpected(&yan_diag::message("parse.name_or_literal", &[])),
        }
    }

    fn expr(&mut self) -> PResult<Expr> {
        if matches!(self.peek(), Tok::Name(_)) {
            let start = self.pos;
            let span = self.span();
            if let Ok(path) = self.path()
                && self.ahead("(")
            {
                return Ok(Expr::Call(self.call_rest(path, span)?));
            }
            self.pos = start;
        }
        Ok(Expr::Atom(self.atom()?))
    }

    fn exprs(&mut self) -> PResult<Vec<Expr>> {
        let mut out = vec![self.expr()?];
        while self.eat_punct(",") {
            out.push(self.expr()?);
        }
        Ok(out)
    }

    fn pat(&mut self) -> PResult<Pat> {
        self.nested(Self::pat_inner)
    }

    fn pat_inner(&mut self) -> PResult<Pat> {
        let first = self.pat_one()?;
        if !self.is_punct("|") {
            return Ok(first);
        }
        let mut alts = vec![first];
        while self.eat_punct("|") {
            alts.push(self.pat_one()?);
        }
        Ok(Pat::Or(alts))
    }

    fn pat_one(&mut self) -> PResult<Pat> {
        if self.eat_kw("_") {
            return Ok(Pat::Wild);
        }
        if let Some(lo) = self.literal() {
            if self.eat_punct("..=") {
                return match self.literal() {
                    Some(hi) => Ok(Pat::Range(lo, hi)),
                    None => self.unexpected(&yan_diag::message("parse.literal", &[])),
                };
            }
            return Ok(Pat::Lit(lo));
        }
        if self.is_punct("(") {
            return Ok(Pat::Tuple(self.list("(", ")", Self::pat)?));
        }
        if self.is_punct("[") {
            let open = self.pos;
            self.bump();
            let mut elems = Vec::new();
            let mut rest = None;
            while !self.is_punct("]") && !self.at_eof() {
                if self.eat_punct("..") {
                    rest = Some(if matches!(self.peek(), Tok::Name(_)) {
                        Some(self.name()?)
                    } else {
                        None
                    });
                    break;
                }
                elems.push(self.pat()?);
                if !self.eat_punct(",") {
                    break;
                }
            }
            self.close("]", open)?;
            return Ok(Pat::Slice { elems, rest });
        }
        let path = self.type_path()?;
        if !self.is_punct("{") {
            // A name binds; a copy's one segment is a path (`std.encoding.EncodingError`).
            return Ok(if path.len() == 1 && !path[0].contains('.') {
                Pat::Bind(path.into_iter().next().expect("one name"))
            } else {
                Pat::Ctor { path, fields: None }
            });
        }
        let open = self.pos;
        self.bump();
        let mut fields = Vec::new();
        let mut rest = false;
        loop {
            if self.eat_punct("..") {
                rest = true;
                break;
            }
            let n = self.name()?;
            self.expect_punct(":")?;
            fields.push((n, self.pat()?));
            if !self.eat_punct(",") {
                break;
            }
        }
        self.close("}", open)?;
        Ok(Pat::Ctor {
            path,
            fields: Some((fields, rest)),
        })
    }

    fn const_val(&mut self) -> PResult<ConstVal> {
        self.nested(Self::const_val_inner)
    }

    fn const_val_inner(&mut self) -> PResult<ConstVal> {
        if let Some(l) = self.literal() {
            return Ok(ConstVal::Lit(l));
        }
        if self.is_punct("[") {
            return Ok(ConstVal::List(self.list("[", "]", Self::const_val)?));
        }
        if self.is_punct("(") {
            return Ok(ConstVal::Tuple(self.list("(", ")", Self::const_val)?));
        }
        if !matches!(self.peek(), Tok::Name(_)) {
            return self.unexpected(&yan_diag::message("parse.constant", &[]));
        }
        let path = self.path()?;
        let fields = if self.is_punct("{") {
            Some(self.list("{", "}", |p| {
                let n = p.name()?;
                p.expect_punct(":")?;
                Ok((n, p.const_val()?))
            })?)
        } else {
            None
        };
        if fields.is_none() && self.is_punct("(") {
            return Ok(ConstVal::Call(path, self.list("(", ")", Self::attr_arg)?));
        }
        Ok(ConstVal::Path {
            path: crate::std_copy::read(path),
            fields,
        })
    }
}

#[cfg(test)]
mod resource_tests {
    use super::*;

    #[test]
    fn constants_stop_at_the_shared_nesting_limit() {
        assert!(
            parse_const(&format!(
                "{}0{}",
                "[".repeat(MAX_NESTING - 1),
                "]".repeat(MAX_NESTING - 1)
            ))
            .is_ok()
        );
        let error = parse_const(&format!(
            "{}0{}",
            "[".repeat(MAX_NESTING),
            "]".repeat(MAX_NESTING)
        ))
        .unwrap_err();
        assert!(error.contains("nesting"), "{error}");
    }

    #[test]
    fn call_lookahead_keeps_refinement_arguments_and_bounds_nested_types() {
        let ty = |n| {
            let ty = (0..n).fold("i64".to_owned(), |ty, _| {
                format!("{{x: i64 | check[{ty}](let x)}}")
            });
            format!("module m\n\nrecord R {{ field: {ty} }}\n")
        };
        let (m, d) = parse("m.yir", &ty(3));
        assert!(m.is_some(), "{d:?}");
        let (_, d) = parse("m.yir", &ty(MAX_NESTING + 1));
        assert!(d.iter().any(|d| d.message.contains("nesting")), "{d:?}");
    }
}
