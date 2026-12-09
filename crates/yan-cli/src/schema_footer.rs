//! Bound the compact Thrift schema before handing it to Parquet's recursive schema decoder.

use std::fs::File;
use std::io::{Read, Seek, SeekFrom};

const FOOTER_BYTES: u64 = 16 << 20;
const COLUMNS: usize = 4096;
const COLUMN_NAME_BYTES: usize = 1 << 20;

pub(crate) fn read(file: &mut File) -> Result<Vec<u8>, String> {
    let len = file.metadata().map_err(|e| e.to_string())?.len();
    let mut trailer = [0; 8];
    file.seek(SeekFrom::End(-8))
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
    while let Some((id, ty)) = input.field(&mut last)? {
        // FileMetaData.schema is the list of SchemaElements, in preorder.
        if id == 2 {
            if ty != LIST {
                return Err(INVALID);
            }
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
                                return Err(
                                    "Parquet column is nested; only flat schemas are generated",
                                );
                            }
                        }
                        (3, I32) => {
                            if input.signed()? == 2 && i > 0 {
                                return Err(
                                    "Parquet column is repeated; only flat schemas are generated",
                                );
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
            return if root_children == (n - 1) as i64 {
                Ok(())
            } else {
                Err("Parquet schema is not a flat column list")
            };
        }
        input.skip(ty, 16, false)?;
    }
    Err("Parquet footer has no schema")
}
