//! Preflight the storage involved in cloning a value or retaining a snapshot of it.

use crate::{R, Stop, Sym, Value, allocation};
use std::mem::size_of;

pub(crate) fn take(left: &mut usize, count: usize, width: usize) -> R<()> {
    *left -= allocation(count, width, *left)?;
    Ok(())
}

pub(crate) fn slice(xs: &[Value], left: &mut usize) -> R<usize> {
    let before = *left;
    take(left, xs.len(), size_of::<Value>())?;
    for v in xs {
        value(v, left, false)?;
    }
    Ok(before - *left)
}

pub(crate) fn value(v: &Value, left: &mut usize, shared: bool) -> R<()> {
    measure(v, left, shared, false)
}

pub(crate) fn display(v: &Value, left: &mut usize) -> R<()> {
    measure(v, left, true, true)
}

fn measure(v: &Value, left: &mut usize, shared: bool, display: bool) -> R<()> {
    let mut todo = vec![v];
    while let Some(v) = todo.pop() {
        macro_rules! children {
            ($n:expr, $width:expr, $iter:expr) => {{
                take(left, $n, $width)?;
                todo.extend($iter);
            }};
        }
        match v {
            Value::Cap(s) => take(left, s.len(), 1)?,
            Value::Str(s) | Value::Path(s) if shared => take(left, s.len(), 1)?,
            Value::StrView(t) if shared => take(left, t.s.len(), 1)?,
            Value::WindowsPath(p) if shared => {
                take(left, p.text.len(), 1)?;
                take(left, p.folded().len(), 1)?;
            }
            Value::Zone(z) if shared => take(left, z.id().len(), 1)?,
            Value::Bytes(b) if shared => take(left, b.len(), 1)?,
            Value::ByteArray(b) => take(left, b.len(), 1)?,
            Value::BigInt(n) => take(
                left,
                usize::try_from(n.bits().div_ceil(64)).map_err(|_| Stop::Limit("heap"))?,
                8,
            )?,
            Value::List(xs) | Value::Tuple(xs) | Value::Heap(xs) | Value::SortedSet(xs) => {
                children!(xs.len(), size_of::<Value>(), xs);
            }
            Value::Deque(xs, _) => children!(xs.len(), size_of::<Value>(), xs),
            Value::Set(xs) => children!(xs.len(), 2 * size_of::<Value>(), xs.iter().map(|k| &k.0)),
            Value::SortedMap(xs) => children!(
                xs.len(),
                2 * size_of::<Value>(),
                xs.iter().flat_map(|(k, v)| [k, v])
            ),
            Value::Dict(xs) => children!(
                xs.len(),
                3 * size_of::<Value>(),
                xs.iter().flat_map(|(k, v)| [&k.0, v])
            ),
            // Type and field names are shared (#3387), so as for `Str` only a retained or shown
            // value charges their text.
            Value::Data { name, fields } => {
                children!(
                    fields.len(),
                    size_of::<(Sym, Value)>(),
                    fields.iter().map(|(_, v)| v)
                );
                if shared {
                    take(left, name.len(), 1)?;
                    for (name, _) in fields {
                        take(left, name.len(), 1)?;
                    }
                }
            }
            Value::Dyn(_, v) => children!(1, size_of::<Value>(), [v.as_ref()]),
            Value::Secret(_) if display => take(left, "Secret(***)".len(), 1)?,
            Value::Closure(_) if display => take(left, "<function>".len(), 1)?,
            Value::Secret(v) if shared => children!(1, size_of::<Value>(), [v.as_ref()]),
            Value::View(run) if shared => {
                children!(run.items.len(), size_of::<Value>(), run.items.iter())
            }
            Value::Closure(c) if shared => {
                children!(c.captured.len(), size_of::<Value>(), c.captured.iter())
            }
            _ => {}
        }
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn a_clone_charges_no_record_names() {
    let none = Value::Data {
        name: "None".into(),
        fields: Vec::new(),
    };
    assert!(value(&none, &mut 0, false).is_ok());
    assert!(matches!(
        value(&none, &mut 0, true),
        Err(Stop::Limit("heap"))
    ));
}
