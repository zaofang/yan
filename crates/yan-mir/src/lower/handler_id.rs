//! Which capability a handler value is (7.2, R672): a `Var` bound from a handler parameter or a
//! closure capture carries its capability trait, so a call's `cap fs` argument is checked to be
//! an `Fs` handler and never a value of another capability passed in its place.

use super::*;

/// The capability trait of the handler parameter `name` among `params`, if it is one.
pub(super) fn param_handler(
    types: &Types,
    params: &[y::Param],
    name: &str,
) -> Option<&'static str> {
    params
        .iter()
        .filter_map(|p| handler_cap(types, p))
        .find_map(|(n, kind)| (n == name).then_some(kind))
}

impl Fn<'_, '_> {
    /// The operands for a callee's `Fs` parameter given `given`; `main` binds its own.
    pub(super) fn fs_handler_arg(
        &mut self,
        given: Option<&str>,
        callee_main: bool,
    ) -> R<Vec<Operand>> {
        let Some(n) = given else {
            return unsupported("a call without its required Fs handler");
        };
        let v = self.name(n)?;
        if v.handler != Some("Fs") {
            return unsupported("a call with a handler that is not Fs");
        }
        Ok(if callee_main {
            Vec::new()
        } else {
            Self::ops(v)
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn filesystem_lowering_requires_an_fs_handler() {
        let src = "module t
fn main(cap fs: Fs) -> Unit {
    std.fs.read(cap fs, let \"fixture\")
    ret ()
}
";
        for invalid in [
            src.replace("cap fs, ", ""),
            src.replace("cap fs: Fs", "cap fs: Io"),
        ] {
            let (m, d) = yan_core::parse("t.yir", &invalid);
            assert!(d.is_empty(), "{d:?}");
            let Err(error) = lower(&m.unwrap()) else {
                panic!("missing or mismatched Fs handler accepted");
            };
            // The declared-capability check (`authority.rs`) or the handler check refuses it.
            assert!(
                error.contains("declared `Fs` capability") || error.contains("active Fs handler"),
                "{error}"
            );
        }
    }
}
