//! `drop x` of a statically known variant as drops of its fields, and `reuse x as Ctor`, which
//! gives the blocks of `x` to the new value (5.3 steps 2 and 3).

use super::*;
use yan_check::own;

/// Blocks without an owner, each with its size in words.
pub(super) type Spare = Vec<(usize, Operand)>;

impl<'m> Fn<'_, 'm> {
    /// Whether a drop of an `s` that holds `variant` is the drops of its fields: the `drop` of a
    /// type that has its own takes the whole value.
    pub(super) fn splits(&self, s: &Shape, variant: &str) -> bool {
        s.variant(variant).is_some() && self.custom_drop(s).is_none()
    }

    /// `reuse n as c`, where `n` holds `variant` and every field of it that owns something has
    /// moved: a boxed field of `c` goes into the block of a boxed field of `n` of its size. A
    /// block that no field takes is freed. `gone` is what `c` consumes.
    pub(super) fn reuse(
        &mut self,
        n: &str,
        c: &y::Ctor,
        variant: Option<&y::Name>,
        mut gone: own::Consumption,
    ) -> R<()> {
        let (at, shape) = self.place_to_write(&moves::place(n))?;
        let old = self.read(&at, &shape);
        let Some((_, mut k, fs)) = variant.and_then(|v| shape.variant(v)) else {
            return unsupported("`reuse` of a value whose variant is not known");
        };
        let mut spare = Spare::new();
        for (_, s) in fs {
            if let Shape::Boxed(inner) = s {
                let p = self.var(Shape::Ptr);
                self.copy_to(&p.locals, vec![old[k].clone()]);
                spare.push((inner.get().width(), Self::ops(&p).remove(0)));
            }
            k += s.width();
        }
        // The parts of `n` itself go before the new value takes their blocks.
        let (own, others) = gone.partial.into_iter().partition(|(root, _)| root == n);
        gone.partial = others;
        self.mark_consumed(&own::Consumption {
            whole: Vec::new(),
            partial: own,
        });
        let new = self.ctor(c, &shape, &mut spare)?;
        for (_, p) in spare {
            self.free(RtFn::EnvFree, p);
        }
        // Its operands may be slots of the local itself.
        let v = self.var(shape);
        self.copy_to(&v.locals, new);
        self.write(&at, Self::ops(&v));
        self.mark_consumed(&gone);
        self.forget_sides(n);
        Ok(())
    }

    /// A box holding the value `v`, which it takes: a spare block of its size, or a new one.
    pub(super) fn boxed_in(&mut self, v: Vec<Operand>, spare: &mut Spare) -> Operand {
        match spare.iter().position(|(w, _)| *w == v.len()) {
            Some(i) => {
                let (_, p) = spare.remove(i);
                self.write(&At::Words(p.clone(), 0), v);
                p
            }
            None => self.boxed(v),
        }
    }
}
