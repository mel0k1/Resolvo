use super::{Binary, Format, Section, SectionFlags, SymKind, Symbol};
use goblin::pe::PE;

pub fn parse(data: &[u8]) -> Result<Binary, String> {
    let pe = PE::parse(data).map_err(|e| format!("pe: {e}"))?;
    let base = pe.image_base as u64;
    let entry = base + pe.entry as u64;
    let mut sections = Vec::new();
    for s in &pe.sections {
        let vsize = s.virtual_size.max(s.size_of_raw_data) as u64;
        let raw = s.pointer_to_raw_data as usize;
        let rawsize = s.size_of_raw_data as usize;
        let end = (raw + rawsize).min(data.len());
        let bytes = if raw < data.len() && rawsize > 0 {
            data[raw..end.max(raw)].to_vec()
        } else {
            Vec::new()
        };
        let name = String::from_utf8_lossy(&s.name)
            .trim_end_matches('\0')
            .to_string();
        sections.push(Section {
            name: if name.is_empty() {
                format!("sec{}", sections.len())
            } else {
                name
            },
            va: base + s.virtual_address as u64,
            vsize,
            bytes,
            flags: SectionFlags {
                r: s.characteristics & 0x4000_0000 != 0,
                w: s.characteristics & 0x8000_0000 != 0,
                x: s.characteristics & 0x2000_0000 != 0,
            },
        });
    }
    let mut symbols = Vec::new();
    for exp in &pe.exports {
        if let Some(name) = &exp.name {
            if !name.is_empty() {
                symbols.push(Symbol {
                    name: name.to_string(),
                    addr: base + exp.rva as u64,
                    size: 0,
                    kind: SymKind::Func,
                });
            }
        }
    }
    for imp in &pe.imports {
        if imp.name.is_empty() {
            continue;
        }
        symbols.push(Symbol {
            name: imp.name.to_string(),
            addr: base + imp.rva as u64,
            size: 0,
            kind: SymKind::Import,
        });
    }
    Ok(Binary {
        format: Format::Pe,
        base,
        entry,
        sections,
        symbols,
    })
}
