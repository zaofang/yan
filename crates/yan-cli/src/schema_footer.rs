//! Bound the compact Thrift schema before handing it to Parquet's recursive schema decoder.

use std::fs::File;
use std::io::{Read, Seek, SeekFrom};

const FOOTER_BYTES: u64 = 16 << 20;
const COLUMNS: usize = 4096;
const COLUMN_NAME_BYTES: usize = 1 << 20;

pub(crate) fn read(file: &mut File) -> Result<Vec<u8>, String> {
    // One captured length places both the trailer and the footer, even if the file grows.
    let len = file.metadata().map_err(|e| e.to_string())?.len();
    if len < 12 {
        return Err("expected a Parquet footer".into());
    }
    let mut trailer = [0; 8];
    file.seek(SeekFrom::Start(len - 8))
        .and_then(|_| file.read_exact(&mut trailer))
        .map_err(|e| e.to_string())?;
    if &trailer[4..] != b"PAR1" {
        return Err("expected a Parquet footer".into());
    }
    let size = u64::from(u32::from_le_bytes(trailer[..4].try_into().unwrap()));
    if size > FOOTER_BYTES || size + 12 > len {
        return Err(format!("invalid Parquet footer size: {size} bytes"));
    }
    let mut footer = vec![0; size as usize];
    file.seek(SeekFrom::Start(len - 8 - size))
        .and_then(|_| file.read_exact(&mut footer))
        .map_err(|e| e.to_string())?;
    check(&footer)?;
    Ok(footer)
}

type Result<T, E = &'static str> = std::result::Result<T, E>;
const INVALID: &str = "malformed compact Thrift in Parquet schema";
const I32: u8 = 5;
const I64: u8 = 6;
const BINARY: u8 = 8;
const LIST: u8 = 9;
const STRUCT: u8 = 12;

struct Compact<'a>(&'a [u8]);

impl Compact<'_> {
    fn byte(&mut self) -> Result<u8> {
        Ok(self.take(1)?[0])
    }

    fn take(&mut self, n: usize) -> Result<&[u8]> {
        let (v, rest) = self.0.split_at_checked(n).ok_or(INVALID)?;
        self.0 = rest;
        Ok(v)
    }

    fn varint(&mut self) -> Result<u64> {
        let mut n = 0;
        for shift in (0..64).step_by(7) {
            let b = self.byte()?;
            if shift == 63 && b > 1 {
                return Err(INVALID);
            }
            n |= u64::from(b & 127) << shift;
            if b < 128 {
                return Ok(n);
            }
        }
        Err(INVALID)
    }

    fn signed(&mut self) -> Result<i64> {
        let n = self.varint()?;
        Ok((n >> 1) as i64 ^ -((n & 1) as i64))
    }

    fn len(&mut self) -> Result<usize> {
        let len = usize::try_from(self.varint()?).map_err(|_| INVALID)?;
        if len > self.0.len() {
            return Err(INVALID);
        }
        Ok(len)
    }

    fn field(&mut self, last: &mut i16) -> Result<Option<(i16, u8)>> {
        let head = self.byte()?;
        if head == 0 {
            return Ok(None);
        }
        let delta = i16::from(head >> 4);
        *last = if delta == 0 {
            i16::try_from(self.signed()?).map_err(|_| INVALID)?
        } else {
            last.checked_add(delta).ok_or(INVALID)?
        };
        Ok(Some((*last, head & 15)))
    }

    fn list(&mut self) -> Result<(usize, u8)> {
        let head = self.byte()?;
        let size = usize::from(head >> 4);
        Ok((if size == 15 { self.len()? } else { size }, head & 15))
    }

    fn skip(&mut self, ty: u8, depth: u8, element: bool) -> Result<()> {
        if depth == 0 {
            return Err("Parquet metadata is too deeply nested");
        }
        match ty {
            1 | 2 if element => {
                if !matches!(self.byte()?, 1 | 2) {
                    return Err(INVALID);
                }
            }
            1 | 2 => {}
            3 => {
                self.take(1)?;
            }
            4..=6 => {
                self.varint()?;
            }
            7 => {
                self.take(8)?;
            }
            BINARY => {
                let len = self.len()?;
                self.take(len)?;
            }
            LIST | 10 => {
                let (n, item) = self.list()?;
                for _ in 0..n {
                    self.skip(item, depth - 1, true)?;
                }
            }
            11 => {
                let n = self.len()?;
                if n != 0 {
                    let types = self.byte()?;
                    for _ in 0..n {
                        self.skip(types >> 4, depth - 1, true)?;
                        self.skip(types & 15, depth - 1, true)?;
                    }
                }
            }
            STRUCT => {
                let mut last = 0;
                while let Some((_, t)) = self.field(&mut last)? {
                    self.skip(t, depth - 1, false)?;
                }
            }
            13 => {
                self.take(16)?;
            }
            _ => return Err(INVALID),
        }
        Ok(())
    }
}

fn check(footer: &[u8]) -> Result<()> {
    let mut input = Compact(footer);
    let mut last = 0;
    // FileMetaData's required fields: version, schema, num_rows and row_groups (possibly empty).
    let mut required = [false; 4];
    while let Some((id, ty)) = input.field(&mut last)? {
        match (id, ty) {
            (1, I32) | (3, I64) | (4, LIST) => {
                required[id as usize - 1] = true;
                input.skip(ty, 16, false)?;
            }
            (2, LIST) => {
                schema(&mut input)?;
                required[1] = true;
            }
            (1..=4, _) => return Err(INVALID),
            _ => input.skip(ty, 16, false)?,
        }
    }
    match required {
        [_, false, _, _] => Err("Parquet footer has no schema"),
        [true, true, true, true] => Ok(()),
        _ => Err("Parquet footer is missing required metadata"),
    }
}

/// FileMetaData.schema: the list of SchemaElements, in preorder.
fn schema(input: &mut Compact) -> Result<()> {
    let (n, element) = input.list()?;
    if element != STRUCT || n == 0 || n > COLUMNS + 1 {
        return Err("invalid or oversized Parquet column count");
    }
    let mut name_bytes = 0;
    let mut root_children = 0;
    for i in 0..n {
        let mut last = 0;
        let mut children = 0;
        while let Some((id, ty)) = input.field(&mut last)? {
            match (id, ty) {
                (4, BINARY) => {
                    let len = input.len()?;
                    input.take(len)?;
                    name_bytes += len;
                    if name_bytes > COLUMN_NAME_BYTES {
                        return Err("Parquet column names exceed the byte limit");
                    }
                }
                // SchemaElement.num_children and repetition_type.
                (5, I32) => {
                    children = input.signed()?;
                    if i > 0 && children != 0 {
                        return Err("Parquet column is nested; only flat schemas are generated");
                    }
                }
                (3, I32) => {
                    if input.signed()? == 2 && i > 0 {
                        return Err("Parquet column is repeated; only flat schemas are generated");
                    }
                }
                (3..=5, _) => return Err(INVALID),
                _ => input.skip(ty, 16, false)?,
            }
        }
        if i == 0 {
            root_children = children;
        }
    }
    if root_children == (n - 1) as i64 {
        Ok(())
    } else {
        Err("Parquet schema is not a flat column list")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A FileMetaData footer: version, a flat schema `root { INT32 a }`, num_rows, and then
    /// `rest` before the stop byte.
    fn footer(rest: &[u8]) -> Vec<u8> {
        let mut f = vec![0x15, 0x02, 0x19, 0x2C];
        f.extend([0x48, 4]);
        f.extend(b"root");
        f.extend([
            0x15, 0x02, 0x00, 0x15, 0x02, 0x38, 1, b'a', 0x00, 0x16, 0x00,
        ]);
        f.extend(rest);
        f.push(0x00);
        f
    }

    #[test]
    fn footers_must_carry_the_required_metadata() {
        // An empty row_groups list is accepted; an absent one is not.
        assert_eq!(check(&footer(&[0x19, 0x0C])), Ok(()));
        assert!(check(&footer(&[])).is_err());
    }

    #[test]
    fn a_file_too_short_for_a_footer_is_refused_by_name() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("short.parquet");
        std::fs::write(&path, b"PAR1").unwrap();
        let err = read(&mut File::open(&path).unwrap()).unwrap_err();
        assert_eq!(err, "expected a Parquet footer");
    }
}
