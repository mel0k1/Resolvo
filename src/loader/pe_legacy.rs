use super::{cstring, rd16, rd32, rd64, Binary, Format, Section, SectionFlags, SymKind, Symbol};

fn map_rva(sections: &[Section], rva: u64) -> Option<usize> {
    let s = sections
        .iter()
        .find(|s| rva >= s.va && rva < s.va + s.vsize)?;
    let off = (rva - s.va) as usize;
    if off < s.bytes.len() {
        Some(off)
    } else {
        None
    }
}

fn parse_exports(
    data: &[u8],
    sections: &[Section],
    dirs_off: usize,
    image_base: u64,
) -> Vec<Symbol> {
    let mut out = Vec::new();
    let exp_rva = match rd32(data, dirs_off) {
        Ok(v) if v != 0 => v as u64,
        _ => return out,
    };
    let e = match map_rva(sections, exp_rva) {
        Some(o) if o + 40 <= data.len() => o,
        _ => return out,
    };
    let base = rd32(data, e + 16).unwrap_or(0) as u64;
    let n_funcs = rd32(data, e + 20).unwrap_or(0) as usize;
    let n_names = rd32(data, e + 24).unwrap_or(0) as usize;
    let names_rva = rd32(data, e + 32).unwrap_or(0) as u64;
    let ords_rva = rd32(data, e + 36).unwrap_or(0) as u64;
    let funcs_rva = rd32(data, e + 28).unwrap_or(0) as u64;
    let n_names = n_names.min(n_funcs);
    for i in 0..n_names {
        let name_rva = match map_rva(sections, names_rva + 4 * i as u64) {
            Some(o) => rd32(data, o).unwrap_or(0) as u64,
            None => continue,
        };
        let ord_idx = match map_rva(sections, ords_rva + 2 * i as u64) {
            Some(o) => rd16(data, o).unwrap_or(0) as usize,
            None => continue,
        };
        if ord_idx >= n_funcs {
            continue;
        }
        let fn_rva = match map_rva(sections, funcs_rva + 4 * ord_idx as u64) {
            Some(o) => rd32(data, o).unwrap_or(0) as u64,
            None => continue,
        };
        if fn_rva == 0 {
            continue;
        }
        let name = map_rva(sections, name_rva)
            .map(|o| cstring(data, o, 128))
            .unwrap_or_default();
        out.push(Symbol {
            name,
            addr: image_base + fn_rva,
            size: 0,
            kind: SymKind::Func,
        });
    }
    let _ = base;
    out
}

pub fn parse(data: &[u8]) -> Result<Binary, String> {
    if data.len() < 64 {
        return Err("truncated PE".into());
    }
    let pe_off = rd32(data, 0x3c)? as usize;
    if pe_off + 24 > data.len() || &data[pe_off..pe_off + 4] != b"PE\0\0" {
        return Err("missing PE signature".into());
    }
    let coff = pe_off + 4;
    let machine = rd16(data, coff)?;
    if machine != 0x8664 {
        return Err(format!("unsupported PE machine {machine:#x}, only x86-64"));
    }
    let nsec = rd16(data, coff + 2)? as usize;
    let sizeopt = rd16(data, coff + 16)? as usize;
    let opt = coff + 20;
    if opt + sizeopt > data.len() {
        return Err("truncated optional header".into());
    }
    let magic = rd16(data, opt)?;
    if magic != 0x20b {
        return Err("only PE32+ (0x20b) is supported".into());
    }
    let entry_rva = rd32(data, opt + 16)? as u64;
    let base = rd64(data, opt + 24)?;
    let dirs_off = opt + 112;
    let sect = opt + sizeopt;
    if sect + nsec * 40 > data.len() {
        return Err("truncated section table".into());
    }
    let mut sections = Vec::new();
    for i in 0..nsec {
        let e = sect + i * 40;
        let mut name = cstring(data, e, 8);
        if name.is_empty() {
            name = format!("sec{i}");
        }
        let vsize = rd32(data, e + 8)? as u64;
        let va = rd32(data, e + 12)? as u64;
        let rawsize = rd32(data, e + 16)? as usize;
        let rawptr = rd32(data, e + 20)? as usize;
        let chars = rd32(data, e + 36)?;
        let end = rawptr.saturating_add(rawsize).min(data.len());
        let bytes = if rawptr < data.len() && rawsize > 0 {
            data[rawptr..end].to_vec()
        } else {
            Vec::new()
        };
        sections.push(Section {
            name,
            va: base + va,
            vsize: vsize.max(rawsize as u64),
            bytes,
            flags: SectionFlags {
                r: chars & 0x4000_0000 != 0,
                w: chars & 0x8000_0000 != 0,
                x: chars & 0x2000_0000 != 0,
            },
        });
    }
    let symbols = parse_exports(data, &sections, dirs_off, base);
    Ok(Binary {
        format: Format::Pe,
        base,
        entry: base + entry_rva,
        sections,
        symbols,
    })
}
