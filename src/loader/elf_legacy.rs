use super::{rd16, rd32, rd64, Format, Section, SectionFlags, SymKind, Symbol, Binary};

const SHT_SYMTAB: u32 = 2;
const SHT_DYNSYM: u32 = 11;
const STT_FUNC: u8 = 2;
const PT_LOAD: u32 = 1;
const PF_X: u32 = 1;
const PF_W: u32 = 2;
const PF_R: u32 = 4;

fn cstr_at(data: &[u8], off: usize, cap: usize) -> String {
    let mut end = off;
    while end < data.len() && end - off < cap && data[end] != 0 {
        end += 1;
    }
    String::from_utf8_lossy(&data[off..end]).into_owned()
}

fn read_symbols(
    data: &[u8],
    symtabs: &[(u64, u64, u32, u64)],
    strtabs: &[(u32, u64, u64)],
) -> Vec<Symbol> {
    let mut out = Vec::new();
    for &(sh_off, sh_size, sh_link, sh_entsize) in symtabs.iter() {
        let strtab = strtabs
            .iter()
            .find(|(idx, _, _)| *idx == sh_link)
            .map(|&(_, off, _)| (off, sh_size));
        let entsize = sh_entsize.max(24) as usize;
        let n = (sh_size / entsize as u64) as usize;
        for i in 0..n {
            let e = sh_off as usize + i * entsize;
            if e + 24 > data.len() {
                break;
            }
            let st_name = rd32(data, e).unwrap_or(0) as usize;
            let st_info = data.get(e + 4).copied().unwrap_or(0);
            let st_value = rd64(data, e + 8).unwrap_or(0);
            let st_size = rd64(data, e + 16).unwrap_or(0);
            let st_shndx = data
                .get(e + 6..e + 8)
                .map(|b| u16::from_le_bytes([b[0], b[1]]))
                .unwrap_or(0);
            let addr = st_value;
            let _ = st_shndx;
            if st_info & 0xf != STT_FUNC || addr == 0 {
                continue;
            }
            let mut name = String::new();
            if st_name != 0 {
                if let Some((off, _)) = strtab {
                    let no = off as usize + st_name;
                    if no < data.len() {
                        name = cstr_at(data, no, 128);
                    }
                }
            }
            if name.is_empty() {
                continue;
            }
            out.push(Symbol {
                name,
                addr,
                size: st_size,
                kind: SymKind::Func,
            });
        }
    }
    out
}

pub fn parse(data: &[u8]) -> Result<Binary, String> {
    if data.len() < 64 {
        return Err("truncated ELF".into());
    }
    if data[4] != 2 {
        return Err("only ELF64 is supported".into());
    }
    let machine = rd16(data, 0x12)?;
    if machine != 62 {
        return Err(format!("unsupported ELF machine {machine}, only x86-64"));
    }
    let entry = rd64(data, 0x18)?;
    let phoff = rd64(data, 0x20)?;
    let shoff = rd64(data, 0x28)?;
    let phentsize = rd16(data, 0x36)? as u64;
    let phnum = rd16(data, 0x38)? as u64;
    let shentsize = rd16(data, 0x3a)? as u64;
    let shnum = rd16(data, 0x3c)? as u64;

    let mut sections = Vec::new();
    let mut min_load = u64::MAX;
    for i in 0..phnum {
        let e = phoff as usize + (i * phentsize.max(56)) as usize;
        if e + 56 > data.len() {
            break;
        }
        let p_type = rd32(data, e)?;
        if p_type != PT_LOAD {
            continue;
        }
        let p_flags = rd32(data, e + 4)?;
        let p_offset = rd64(data, e + 8)?;
        let p_vaddr = rd64(data, e + 16)?;
        let p_filesz = rd64(data, e + 32)?;
        let p_memsz = rd64(data, e + 40)?;
        let start = p_offset.min(data.len() as u64) as usize;
        let end = (p_offset + p_filesz).min(data.len() as u64) as usize;
        let bytes = data[start..end.max(start)].to_vec();
        sections.push(Section {
            name: format!("load{i}"),
            va: p_vaddr,
            vsize: p_memsz.max(p_filesz),
            bytes,
            flags: SectionFlags {
                r: p_flags & PF_R != 0,
                w: p_flags & PF_W != 0,
                x: p_flags & PF_X != 0,
            },
        });
        if p_vaddr != 0 {
            min_load = min_load.min(p_vaddr);
        }
    }
    if sections.is_empty() {
        return Err("ELF has no PT_LOAD segments".into());
    }

    let mut symtabs = Vec::new();
    let mut strtabs: Vec<(u32, u64, u64)> = Vec::new();
    if shoff != 0 && shnum > 0 {
        for i in 0..shnum {
            let e = shoff as usize + (i * shentsize.max(64)) as usize;
            if e + 64 > data.len() {
                break;
            }
            let sh_type = rd32(data, e + 4)?;
            let sh_offset = rd64(data, e + 24)?;
            let sh_size = rd64(data, e + 32)?;
            let sh_link = rd32(data, e + 40)?;
            let sh_entsize = rd64(data, e + 56)?;
            if sh_type == SHT_SYMTAB || sh_type == SHT_DYNSYM {
                symtabs.push((sh_offset, sh_size, sh_link, sh_entsize));
            }
            if sh_type == 3 {
                strtabs.push((i as u32, sh_offset, sh_size));
            }
        }
    }
    let symbols = read_symbols(data, &symtabs, &strtabs);

    Ok(Binary {
        format: Format::Elf,
        base: if min_load == u64::MAX { 0 } else { min_load },
        entry,
        sections,
        symbols,
    })
}
