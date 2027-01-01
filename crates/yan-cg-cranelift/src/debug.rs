//! DWARF line tables and function entries for object emission (T32).

use std::collections::HashMap;
use std::path::{Path, PathBuf};

use gimli::write::{
    Address, AttributeValue, DwarfUnit, EndianVec, LineProgram, LineString, Range, RangeList,
    RelocateWriter, Relocation, RelocationTarget, Sections,
};
use gimli::{Encoding, Format, LineEncoding, RunTimeEndian, constants};
use object::SectionKind;
use object::write::StandardSegment;
use object::write::SymbolSection;
use object::write::{Object, Relocation as ObjRelocation, SectionId, SymbolId};
use object::{BinaryFormat, RelocationEncoding, RelocationFlags, RelocationKind};
use object::{Object as _, ObjectSection as _};
use yan_diag::PULLED;

/// One compiled function: its symbol, extent and `(offset, line)` rows.
pub struct Func {
    pub symbol: SymbolId,
    pub name: String,
    /// The file of the module the function was copied from, when not the entry file.
    pub file: Option<PathBuf>,
    pub size: u64,
    pub rows: Vec<(u32, u32)>,
}

#[derive(Clone)]
pub struct Section {
    pub data: EndianVec<RunTimeEndian>,
    pub relocs: Vec<Relocation>,
}

impl RelocateWriter for Section {
    type Writer = EndianVec<RunTimeEndian>;

    fn writer(&self) -> &Self::Writer {
        &self.data
    }

    fn writer_mut(&mut self) -> &mut Self::Writer {
        &mut self.data
    }

    fn relocate(&mut self, relocation: Relocation) {
        self.relocs.push(relocation);
    }
}

/// Add `.debug_*` sections for `funcs`, defined in `file`, to `obj`.
pub fn add(obj: &mut Object, file: &Path, funcs: &[Func]) -> Result<(), String> {
    // Objects are for the host.
    let endian = if cfg!(target_endian = "little") {
        RunTimeEndian::Little
    } else {
        RunTimeEndian::Big
    };
    // Version 4 keeps every string inline, so only addresses and section offsets need relocations.
    let enc = Encoding {
        format: Format::Dwarf32,
        version: 4,
        address_size: 8,
    };
    // The files of a release build are relative to the package root (19.5), which is then where a
    // debugger must be started.
    let (dir, name) = match file.is_relative() {
        true => (Path::new("."), file.as_os_str()),
        false => (
            file.parent().unwrap_or(Path::new(".")),
            file.file_name().ok_or("source file has no name")?,
        ),
    };
    let bytes = |s: &std::ffi::OsStr| s.to_string_lossy().into_owned().into_bytes();

    let mut dw = DwarfUnit::new(enc);
    let mut lp = LineProgram::new(
        enc,
        LineEncoding::default(),
        LineString::String(bytes(dir.as_os_str())),
        None,
        LineString::String(bytes(name)),
        None,
    );
    let dir_id = lp.default_directory();
    let fid = lp.add_file(LineString::String(bytes(name)), dir_id, None);
    let mut files: HashMap<&Path, _> = HashMap::new();

    let root = dw.unit.root();
    let cu = dw.unit.get_mut(root);
    cu.set(
        constants::DW_AT_producer,
        AttributeValue::String(b"yan".to_vec()),
    );
    cu.set(
        constants::DW_AT_language,
        AttributeValue::Language(constants::DW_LANG_C99),
    );
    cu.set(
        constants::DW_AT_name,
        AttributeValue::String(bytes(file.as_os_str())),
    );
    cu.set(
        constants::DW_AT_comp_dir,
        AttributeValue::String(bytes(dir.as_os_str())),
    );
    cu.set(
        constants::DW_AT_low_pc,
        AttributeValue::Address(Address::Constant(0)),
    );

    for (i, f) in funcs.iter().enumerate() {
        let start = Address::Symbol {
            symbol: i,
            addend: 0,
        };
        let die = dw.unit.add(root, constants::DW_TAG_subprogram);
        let die = dw.unit.get_mut(die);
        die.set(
            constants::DW_AT_name,
            AttributeValue::String(f.name.clone().into_bytes()),
        );
        die.set(constants::DW_AT_low_pc, AttributeValue::Address(start));
        die.set(constants::DW_AT_high_pc, AttributeValue::Udata(f.size));
        die.set(constants::DW_AT_external, AttributeValue::Flag(true));

        let mut prev = 0;
        let mut began = false;
        for &(off, line) in &f.rows {
            if line == 0 || line == prev {
                continue;
            }
            if !began {
                lp.begin_sequence(Some(start));
                began = true;
            }
            prev = line;
            let (file_id, line) = match &f.file {
                Some(path) if line >= PULLED => {
                    let id = match files.get(path.as_path()) {
                        Some(id) => *id,
                        None => {
                            let d = path.parent().filter(|d| !d.as_os_str().is_empty());
                            let d = d.unwrap_or(Path::new("."));
                            let d = lp.add_directory(LineString::String(bytes(d.as_os_str())));
                            let n = path.file_name().ok_or("source file has no name")?;
                            let id = lp.add_file(LineString::String(bytes(n)), d, None);
                            files.insert(path.as_path(), id);
                            id
                        }
                    };
                    (id, line - PULLED)
                }
                _ if line >= PULLED => (fid, line - PULLED),
                _ => (fid, line),
            };
            let row = lp.row();
            row.address_offset = u64::from(off);
            row.file = file_id;
            row.line = u64::from(line);
            row.is_statement = true;
            lp.generate_row();
        }
        if began {
            lp.end_sequence(f.size);
        }
    }
    dw.unit.line_program = lp;

    // The unit's extent lets debuggers map an address back to it.
    let ranges = funcs
        .iter()
        .enumerate()
        .filter(|(_, f)| !f.rows.is_empty())
        .map(|(i, f)| Range::StartLength {
            begin: Address::Symbol {
                symbol: i,
                addend: 0,
            },
            length: f.size,
        })
        .collect();
    let ranges = dw.unit.ranges.add(RangeList(ranges));
    dw.unit.get_mut(root).set(
        constants::DW_AT_ranges,
        AttributeValue::RangeListRef(ranges),
    );

    let blank = Section {
        data: EndianVec::new(endian),
        relocs: Vec::new(),
    };
    let mut sections = Sections::new(blank);
    dw.write(&mut sections).map_err(|e| e.to_string())?;

    let macho = obj.format() == BinaryFormat::MachO;
    let mut added = Vec::new();
    sections
        .for_each(|id, s| {
            if s.data.slice().is_empty() {
                return Ok::<_, String>(());
            }
            let n = id.name();
            let (segment, name) = if macho {
                (
                    obj.segment_name(StandardSegment::Debug).to_vec(),
                    format!("__{}", &n[1..]).into_bytes(),
                )
            } else {
                (Vec::new(), n.as_bytes().to_vec())
            };
            let sec = obj.add_section(segment, name, SectionKind::Debug);
            let mut data = s.data.slice().to_vec();
            let mut relocs = s.relocs.clone();
            if macho {
                // ld64 reads section offsets in object DWARF verbatim; relocating them
                // against section symbols corrupts them and drops the debug map.
                relocs.retain(|r| {
                    if !matches!(r.target, RelocationTarget::Section(_)) {
                        return true;
                    }
                    let le = r.addend.to_le_bytes();
                    let be = r.addend.to_be_bytes();
                    let n = usize::from(r.size);
                    match endian {
                        RunTimeEndian::Little => {
                            data[r.offset..r.offset + n].copy_from_slice(&le[..n])
                        }
                        RunTimeEndian::Big => {
                            data[r.offset..r.offset + n].copy_from_slice(&be[8 - n..])
                        }
                    }
                    false
                });
            }
            obj.set_section_data(sec, data, 1);
            added.push((id, sec, relocs));
            Ok(())
        })
        .map_err(|e| e.to_string())?;

    // lldb reads object DWARF through the linker's debug map and expects each in-place address
    // to be the function's address in the object file, so symbol relocations become
    // section-relative ones whose addend is that address.
    let object_addrs = if macho {
        macho_function_addresses(obj, funcs)?
    } else {
        Vec::new()
    };

    for (_, sec, relocs) in &added {
        for r in relocs {
            let (symbol, addend) = match r.target {
                RelocationTarget::Symbol(i) if macho => {
                    let (section, addr) = object_addrs[i];
                    (obj.section_symbol(section), (addr as i64) + r.addend)
                }
                RelocationTarget::Symbol(i) => (funcs[i].symbol, r.addend),
                RelocationTarget::Section(target) => {
                    let (_, t, _) = added
                        .iter()
                        .find(|(id, ..)| *id == target)
                        .ok_or("relocation to an empty section")?;
                    (obj.section_symbol(*t), r.addend)
                }
            };
            obj.add_relocation(
                *sec,
                ObjRelocation {
                    offset: r.offset as u64,
                    symbol,
                    addend,
                    flags: RelocationFlags::Generic {
                        kind: RelocationKind::Absolute,
                        encoding: RelocationEncoding::Generic,
                        size: r.size * 8,
                    },
                },
            )
            .map_err(|e| e.to_string())?;
        }
    }
    Ok(())
}

/// Section and in-object address of each function, found by laying the object out once.
fn macho_function_addresses(obj: &Object, funcs: &[Func]) -> Result<Vec<(SectionId, u64)>, String> {
    let bytes = obj.write().map_err(|e| e.to_string())?;
    let file = object::read::File::parse(&*bytes).map_err(|e| e.to_string())?;
    funcs
        .iter()
        .map(|f| {
            let sym = obj.symbol(f.symbol);
            let SymbolSection::Section(id) = sym.section else {
                return Err("function symbol is not in a section".to_string());
            };
            let name = obj.section(id).name().ok_or("unnamed section")?;
            let base = file
                .sections()
                .find(|s| s.name() == Ok(name))
                .ok_or("section missing from written object")?
                .address();
            Ok((id, base + sym.value))
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use object::Architecture;

    #[test]
    fn pulled_rows_name_their_module_file() {
        let mut obj = Object::new(
            BinaryFormat::Elf,
            Architecture::X86_64,
            object::Endianness::Little,
        );
        let text = obj.add_section(Vec::new(), b".text".to_vec(), SectionKind::Text);
        let symbol = obj.section_symbol(text);
        let func = |file: Option<&str>, line| Func {
            symbol,
            name: "gen.boom".into(),
            file: file.map(PathBuf::from),
            size: 8,
            rows: vec![(0, line)],
        };
        add(
            &mut obj,
            Path::new("/p/src/main.yag"),
            &[func(Some("/p/src/gen.yag"), PULLED + 2)],
        )
        .unwrap();
        let bytes = obj.write().unwrap();
        assert!(bytes.windows(7).any(|w| w == b"gen.yag"));
    }
}
