use super::{Binary, Format, Section, SectionFlags, SymKind, Symbol};
use goblin::elf::header::EM_X86_64;
use goblin::elf::program_header::PT_LOAD;
use std::collections::HashMap;

pub fn parse(data: &[u8]) -> Result<Binary, String> {
    let elf = goblin::elf::Elf::parse(data).map_err(|e| format!("elf: {e}"))?;
    if elf.header.e_machine != EM_X86_64 {
        return Err(format!(
            "unsupported ELF machine {}, only x86-64",
            elf.header.e_machine
        ));
    }
    let mut sections = Vec::new();
    for ph in elf.program_headers.iter() {
        if ph.p_type != PT_LOAD {
            continue;
        }
        let start = (ph.p_offset as usize).min(data.len());
        let end = ((ph.p_offset + ph.p_filesz) as usize).min(data.len());
        sections.push(Section {
            name: format!("load{}", sections.len()),
            va: ph.p_vaddr,
            vsize: ph.p_memsz.max(ph.p_filesz),
            bytes: data[start..end.max(start)].to_vec(),
            flags: SectionFlags {
                r: ph.p_flags & 4 != 0,
                w: ph.p_flags & 2 != 0,
                x: ph.p_flags & 1 != 0,
            },
        });
    }
    if sections.is_empty() {
        return Err("ELF has no PT_LOAD segments".into());
    }
    let mut min_load = u64::MAX;
    for s in &sections {
        if s.va != 0 {
            min_load = min_load.min(s.va);
        }
    }
    let mut symbols = Vec::new();
    for sym in elf.syms.iter() {
        if sym.is_function() && sym.st_value != 0 {
            if let Some(name) = elf.strtab.get_at(sym.st_name) {
                if !name.is_empty() {
                    symbols.push(Symbol {
                        name: name.to_string(),
                        addr: sym.st_value,
                        size: sym.st_size,
                        kind: SymKind::Func,
                    });
                }
            }
        }
    }
    let mut reloc_names: HashMap<u64, (String, SymKind)> = HashMap::new();
    {
        for r in elf.pltrelocs.iter() {
            if let Some(sym) = elf.dynsyms.get(r.r_sym) {
                if let Some(name) = elf.dynstrtab.get_at(sym.st_name) {
                    if !name.is_empty() {
                        reloc_names.insert(r.r_offset, (name.to_string(), SymKind::Import));
                    }
                }
            }
        }
    }
    for r in elf.dynrelas.iter() {
        let kind = if r.r_type == goblin::elf::reloc::R_X86_64_64 {
            SymKind::Object
        } else if matches!(
            r.r_type,
            goblin::elf::reloc::R_X86_64_JUMP_SLOT | goblin::elf::reloc::R_X86_64_GLOB_DAT
        ) {
            SymKind::Import
        } else {
            continue;
        };
        if !reloc_names.contains_key(&r.r_offset) {
            if let Some(sym) = elf.dynsyms.get(r.r_sym) {
                if let Some(name) = elf.dynstrtab.get_at(sym.st_name) {
                    if !name.is_empty() {
                        reloc_names.insert(r.r_offset, (name.to_string(), kind));
                    }
                }
            }
        }
    }
    for (slot, (name, kind)) in reloc_names {
        symbols.push(Symbol {
            name: name.clone(),
            addr: slot,
            size: 0,
            kind,
        });
        let v = sections
            .iter()
            .find(|s| slot >= s.va && slot < s.va + s.vsize)
            .and_then(|s| {
                let off = (slot - s.va) as usize;
                if off + 8 <= s.bytes.len() {
                    Some(u64::from_le_bytes(
                        s.bytes[off..off + 8].try_into().unwrap(),
                    ))
                } else {
                    None
                }
            });
        if let Some(v) = v {
            let in_exec = sections
                .iter()
                .any(|s| s.flags.x && v >= s.va && v < s.va + s.vsize);
            if in_exec {
                if kind == SymKind::Import {
                    for stub in [v, v.saturating_sub(6)] {
                        symbols.push(Symbol {
                            name: name.clone(),
                            addr: stub,
                            size: 0,
                            kind: SymKind::Import,
                        });
                    }
                }
            }
        }
    }
    Ok(Binary {
        format: Format::Elf,
        base: if min_load == u64::MAX { 0 } else { min_load },
        entry: elf.entry,
        sections,
        symbols,
    })
}
