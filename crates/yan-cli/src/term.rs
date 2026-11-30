//! Prose output styling (Workshop Standard L5, L10). Colours are the standard ANSI indices, so
//! the user's terminal theme applies; `brand/tokens.json` gives Yan's own 16-colour palette.

use std::io::IsTerminal;
use std::sync::OnceLock;

use clap::ValueEnum;
use yan_diag::Severity;

/// `--color` (R1276).
#[derive(Clone, Copy, Debug, Default, PartialEq, ValueEnum)]
pub enum ColorChoice {
    #[default]
    Auto,
    Always,
    Never,
}

static CHOICE: OnceLock<ColorChoice> = OnceLock::new();

/// Records the process's `--color`; set once, from the command line.
pub fn set_choice(c: ColorChoice) {
    let _ = CHOICE.set(c);
}

fn set(var: Option<std::ffi::OsString>) -> Option<String> {
    var.map(|v| v.to_string_lossy().into_owned())
        .filter(|v| !v.is_empty())
}

/// Colour: the flag, then `NO_COLOR`, then `FORCE_COLOR`, then a terminal that is not `dumb`.
fn colour(
    choice: ColorChoice,
    no_color: Option<String>,
    force_color: Option<String>,
    terminal: bool,
    term: Option<String>,
) -> bool {
    match choice {
        ColorChoice::Always => true,
        ColorChoice::Never => false,
        ColorChoice::Auto if no_color.is_some() => false,
        ColorChoice::Auto if force_color.is_some() => true,
        ColorChoice::Auto => terminal && term.as_deref() != Some("dumb"),
    }
}

/// ASCII in place of Unicode glyphs when `TERM` is `dumb` or the locale (the first set of
/// `LC_ALL`, `LC_CTYPE`, `LANG`) names no UTF-8 codeset. No locale at all keeps Unicode.
fn ascii(locale: [Option<String>; 3], term: Option<String>) -> bool {
    let utf8 = |l: &str| {
        let l = l.to_ascii_lowercase();
        l.contains("utf-8") || l.contains("utf8")
    };
    term.as_deref() == Some("dumb")
        || locale
            .into_iter()
            .flatten()
            .next()
            .is_some_and(|l| !utf8(&l))
}

const GLYPHS: [(&str, &str); 4] = [("✗", "x"), ("▲", "!"), ("◆", "*"), ("✓", "ok")];

pub struct Term {
    colour: bool,
    ascii: bool,
}

impl Term {
    /// For standard output, under the process's `--color` and the environment (R1276).
    pub fn stdout() -> Self {
        let env = |k| set(std::env::var_os(k));
        Term {
            colour: colour(
                CHOICE.get().copied().unwrap_or_default(),
                env("NO_COLOR"),
                env("FORCE_COLOR"),
                std::io::stdout().is_terminal(),
                env("TERM"),
            ),
            ascii: ascii([env("LC_ALL"), env("LC_CTYPE"), env("LANG")], env("TERM")),
        }
    }

    /// `s` with its Unicode glyphs spelled in ASCII when the terminal needs it.
    fn glyphs(&self, s: &str) -> String {
        if !self.ascii {
            return s.to_owned();
        }
        GLYPHS
            .iter()
            .fold(s.to_owned(), |s, (from, to)| s.replace(from, to))
    }

    fn paint(&self, sgr: &str, s: &str) -> String {
        let s = &self.glyphs(s);
        if self.colour {
            format!("\x1b[{sgr}m{s}\x1b[0m")
        } else {
            s.to_owned()
        }
    }

    pub fn header(&self) -> String {
        if self.ascii {
            return format!("yan {}", env!("CARGO_PKG_VERSION"));
        }
        format!(
            "{} yan {}",
            self.paint("31", "言"),
            env!("CARGO_PKG_VERSION")
        )
    }

    /// Colours the first line of a rendered diagnostic: glyph, severity and code.
    pub fn diagnostic(&self, severity: Severity, rendered: &str) -> String {
        let sgr = match severity {
            Severity::Error => "1;31",
            Severity::Warning => "33",
            Severity::Note => "34",
        };
        match rendered.split_once('\n') {
            Some((head, rest)) => format!("{}\n{}", self.paint(sgr, head), self.glyphs(rest)),
            None => self.paint(sgr, rendered),
        }
    }

    pub fn summary(&self, files: usize, errors: usize, warnings: usize) -> String {
        let n =
            |k: usize, one: &str, many: &str| format!("{k} {}", if k == 1 { one } else { many });
        let checked = n(files, "file", "files");
        match (errors, warnings) {
            (0, 0) => self.paint("32", &format!("✓ {checked} checked")),
            (0, w) => self.paint(
                "33",
                &format!("▲ {} in {checked}", n(w, "warning", "warnings")),
            ),
            (e, 0) => self.paint(
                "1;31",
                &format!("✗ {} in {checked}", n(e, "error", "errors")),
            ),
            (e, w) => self.paint(
                "1;31",
                &format!(
                    "✗ {}, {} in {checked}",
                    n(e, "error", "errors"),
                    n(w, "warning", "warnings")
                ),
            ),
        }
    }
}

#[cfg(test)]
mod selftest {
    use super::*;

    #[test]
    fn plain_without_colour() {
        let t = Term {
            colour: false,
            ascii: false,
        };
        assert_eq!(t.summary(3, 0, 0), "✓ 3 files checked");
        assert_eq!(t.summary(1, 2, 1), "✗ 2 errors, 1 warning in 1 file");
        assert_eq!(t.summary(2, 0, 1), "▲ 1 warning in 2 files");
        assert_eq!(t.diagnostic(Severity::Error, "a\nb"), "a\nb");
        assert!(t.header().starts_with("言 yan "));
    }

    #[test]
    fn colours_only_the_first_line() {
        let t = Term {
            colour: true,
            ascii: false,
        };
        assert_eq!(
            t.diagnostic(Severity::Warning, "a\nb"),
            "\x1b[33ma\x1b[0m\nb"
        );
    }

    #[test]
    fn colour_precedence_is_flag_no_color_force_color_terminal() {
        let v = |s: &str| Some(s.to_owned());
        let auto = ColorChoice::Auto;
        assert!(colour(ColorChoice::Always, v("1"), None, false, None));
        assert!(!colour(ColorChoice::Never, None, v("1"), true, None));
        assert!(!colour(auto, v("1"), v("1"), true, None));
        assert!(colour(auto, None, v("1"), false, None));
        assert!(colour(auto, None, None, true, v("xterm")));
        assert!(!colour(auto, None, None, true, v("dumb")));
        assert!(!colour(auto, None, None, false, None));
    }

    #[test]
    fn ascii_when_dumb_or_the_first_locale_is_not_utf8() {
        let v = |s: &str| Some(s.to_owned());
        assert!(!ascii([None, None, None], None));
        assert!(!ascii([None, None, v("en_US.UTF-8")], None));
        assert!(!ascii([v("C.utf8"), None, v("C")], None));
        assert!(ascii([v("C"), None, v("en_US.UTF-8")], None));
        assert!(ascii([None, v("POSIX"), None], None));
        assert!(ascii([None, None, None], v("dumb")));
        let t = Term {
            colour: false,
            ascii: true,
        };
        assert_eq!(t.summary(3, 0, 0), "ok 3 files checked");
        assert_eq!(t.summary(1, 2, 0), "x 2 errors in 1 file");
        assert!(t.header().starts_with("yan "));
        assert_eq!(t.diagnostic(Severity::Note, "◆ note\n▲"), "* note\n!");
    }
}
