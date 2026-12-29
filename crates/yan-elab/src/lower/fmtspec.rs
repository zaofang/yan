use super::*;

/// A format spec `[[fill]align][sign][z][#][0][width][grouping][.precision][type]` in CPython
/// 3.12's meaning (SQ20, R1029).
pub(super) struct Spec {
    pub fill: char,
    /// 0 left, 1 right, 2 center, 3 after the sign.
    pub align: u8,
    /// 0 none, 1 `+`, 2 space.
    pub sign: u8,
    /// `z`: a negative zero after rounding shows as zero.
    pub zero: bool,
    /// `#`: the radix prefix, or a float's point kept.
    pub alt: bool,
    pub width: usize,
    /// `,` or `_`.
    pub group: Option<char>,
    pub precision: Option<usize>,
    pub kind: Kind,
}

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Kind {
    /// The value's `show`: `s`, `d`, or no type.
    Show,
    /// `e E f F g G %`, or a float's precision, `#` or `z` with no type; the code point, or 0.
    Float(char),
    /// `x X b o`: the base and whether the digits are upper case.
    Radix(u32, bool),
}

impl Spec {
    pub fn parse(spec: &str, t: &Ty) -> R<Spec> {
        let bad = || {
            unsupported(yan_diag::message(
                "E017.format_specification",
                &[("spec", spec)],
            ))
        };
        let cs: Vec<char> = spec.chars().collect();
        let align_of = |c: char| match c {
            '<' => Some(0),
            '>' => Some(1),
            '^' => Some(2),
            '=' => Some(3),
            _ => None,
        };
        let (mut fill, mut align, mut rest) = match cs.as_slice() {
            [f, a, rest @ ..] if align_of(*a).is_some() => (Some(*f), align_of(*a), rest),
            [a, rest @ ..] if align_of(*a).is_some() => (None, align_of(*a), rest),
            rest => (None, None, rest),
        };
        let integer = matches!(t, Ty::Int | Ty::BigInt) || matches!(t, Ty::Fixed(n) if *n != "f32");
        let numeric = integer || matches!(t, Ty::Float | Ty::Fixed(_));
        let mut sign = 0;
        if let [c @ ('+' | ' ' | '-'), tail @ ..] = rest {
            sign = match c {
                '+' => 1,
                ' ' => 2,
                _ => 0,
            };
            rest = tail;
        }
        let flag = |c: char, rest: &mut &[char]| {
            let on = rest.first() == Some(&c);
            if on {
                *rest = &rest[1..];
            }
            on
        };
        let zero = flag('z', &mut rest);
        let alt = flag('#', &mut rest);
        if flag('0', &mut rest) && fill.is_none() {
            fill = Some('0');
            if align.is_none() && numeric {
                align = Some(3);
            }
        }
        let number = |rest: &mut &[char]| {
            let n = rest.iter().take_while(|c| c.is_ascii_digit()).count();
            let v: String = rest[..n].iter().collect();
            *rest = &rest[n..];
            v.parse::<usize>().ok()
        };
        let width = number(&mut rest).unwrap_or(0);
        let group = match rest {
            [c @ (',' | '_'), tail @ ..] => {
                rest = tail;
                Some(*c)
            }
            _ => None,
        };
        let precision = match rest {
            ['.', tail @ ..] => {
                rest = tail;
                match number(&mut rest) {
                    Some(p) => Some(p),
                    None => return bad(),
                }
            }
            _ => None,
        };
        let ty = match rest {
            [] => None,
            [c] => Some(*c),
            _ => return bad(),
        };
        let float_ty = matches!(ty, Some('e' | 'E' | 'f' | 'F' | 'g' | 'G' | '%'));
        // An `int` converts to `float` for a float type, as CPython; other integer types wait on
        // an exact conversion (#2227).
        let kind = match ty {
            Some(c) if float_ty && matches!(t, Ty::Float | Ty::Int) => Kind::Float(c),
            Some('x') if integer => Kind::Radix(16, false),
            Some('X') if integer => Kind::Radix(16, true),
            Some('b') if integer => Kind::Radix(2, false),
            Some('o') if integer => Kind::Radix(8, false),
            Some('d') if integer => Kind::Show,
            Some('s') if *t == Ty::Str => Kind::Show,
            None if *t == Ty::Float && (precision.is_some() || alt || zero) => Kind::Float('\0'),
            None => Kind::Show,
            _ => return bad(),
        };
        let floating = matches!(kind, Kind::Float(_));
        let ok = if numeric {
            // `,` groups decimal digits only; a precision and `z` belong to the float layouts.
            (group != Some(',') || !matches!(kind, Kind::Radix(..)))
                && (precision.is_none() || floating)
                && (!zero || floating)
                && (*t != Ty::Fixed("f32") || (kind == Kind::Show && !alt && !zero))
        } else {
            // A precision cuts a `str` to that many chars.
            sign == 0
                && !zero
                && !alt
                && group.is_none()
                && align != Some(3)
                && (precision.is_none() || *t == Ty::Str)
        };
        if !ok {
            return bad();
        }
        Ok(Spec {
            fill: fill.unwrap_or(' '),
            align: align.unwrap_or(u8::from(numeric)),
            sign,
            zero,
            alt,
            width,
            group,
            precision,
            kind,
        })
    }
}

impl Lower<'_, '_, '_> {
    /// The text of `a` under `spec`: its digits, then the sign, prefix, grouping and padding.
    pub(super) fn spec_text(&mut self, a: Atom, t: &Ty, spec: &Spec, at: Span) -> Atom {
        let int = |n: i64| let_arg(Atom::Lit(Literal::Int(n.to_string()), at));
        let text = |s: String| let_arg(Atom::Lit(Literal::Str(s), at));
        let shown = match spec.kind {
            Kind::Float(c) => {
                let x = if *t == Ty::Int {
                    let c = call(
                        "std.prelude.float",
                        vec![Ty::Int.targ()],
                        vec![let_arg(a)],
                        at,
                    );
                    self.tmp(&Ty::Float, Rhs::Call(c), at)
                } else {
                    a
                };
                let prec = match (spec.precision, c) {
                    (Some(p), _) => p as i64,
                    (None, '\0') => -1,
                    (None, _) => 6,
                };
                let form = c as i64 + 256 * i64::from(spec.alt) + 512 * i64::from(spec.zero);
                let c = call(
                    "std.fmt.show_float",
                    vec![],
                    vec![let_arg(x), int(prec), int(form)],
                    at,
                );
                self.tmp(&Ty::Str, Rhs::Call(c), at)
            }
            Kind::Radix(base, upper) => {
                let s = self.show(a, t, at);
                let up = let_arg(Atom::Lit(Literal::Bool(upper), at));
                let c = call(
                    "std.prelude.fmt_radix",
                    vec![],
                    vec![let_arg(s), int(base.into()), up],
                    at,
                );
                self.tmp(&Ty::Str, Rhs::Call(c), at)
            }
            Kind::Show => self.show(a, t, at),
        };
        if !matches!(t, Ty::Int | Ty::BigInt | Ty::Float | Ty::Fixed(_)) {
            let shown = match spec.precision {
                Some(p) => {
                    let c = call(
                        "std.prelude.fmt_cut",
                        vec![],
                        vec![let_arg(shown), int(p as i64)],
                        at,
                    );
                    self.tmp(&Ty::Str, Rhs::Call(c), at)
                }
                None => shown,
            };
            let args = vec![
                let_arg(shown),
                int(spec.width as i64),
                int(spec.align.into()),
                text(spec.fill.to_string()),
            ];
            let c = call("std.prelude.fmt_pad", vec![], args, at);
            return self.tmp(&Ty::Str, Rhs::Call(c), at);
        }
        let prefix = match spec.kind {
            Kind::Radix(base, upper) if spec.alt => {
                let p = match base {
                    16 => "0x",
                    2 => "0b",
                    _ => "0o",
                };
                if upper {
                    p.to_uppercase()
                } else {
                    p.to_owned()
                }
            }
            _ => String::new(),
        };
        let every = match (spec.group, spec.kind) {
            (None, _) => 0,
            (Some('_'), Kind::Radix(..)) => 4,
            _ => 3,
        };
        let args = vec![
            let_arg(shown),
            int(spec.sign.into()),
            text(prefix),
            text(spec.group.map(String::from).unwrap_or_default()),
            int(every),
            int(spec.width as i64),
            int(spec.align.into()),
            text(spec.fill.to_string()),
        ];
        let c = call("std.prelude.fmt_num", vec![], args, at);
        self.tmp(&Ty::Str, Rhs::Call(c), at)
    }
}
