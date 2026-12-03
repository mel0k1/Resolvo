pub mod elf;
pub mod elf_legacy;
pub mod pe;
pub mod pe_legacy;
pub mod raw;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Format {
    Pe,
    Elf,
    Raw,
}

#[derive(Clone, Copy, Debug)]
pub struct SectionFlags {
    pub r: bool,
    pub w: bool,
    pub x: bool,
}

#[derive(Clone, Debug)]
pub struct Section {
    pub name: String,
    pub va: u64,
    pub vsize: u64,
    pub bytes: Vec<u8>,
    pub flags: SectionFlags,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SymKind {
    Func,
    Object,
    Other,
    Import,
}

#[derive(Clone, Debug)]
pub struct Symbol {
    pub name: String,
    pub addr: u64,
    pub size: u64,
    pub kind: SymKind,
}

#[derive(Clone, Debug)]
pub struct Binary {
    pub format: Format,
    pub base: u64,
    pub entry: u64,
    pub sections: Vec<Section>,
    pub symbols: Vec<Symbol>,
}

impl Binary {
    pub fn load(path: &str, raw_base: u64) -> Result<Binary, String> {
        let data = std::fs::read(path).map_err(|e| format!("cannot read {path}: {e}"))?;
        Self::from_bytes(&data, raw_base)
    }

    pub fn from_bytes(data: &[u8], raw_base: u64) -> Result<Binary, String> {
        if data.len() >= 2 && &data[0..2] == b"MZ" {
            pe::parse(data).or_else(|_| pe_legacy::parse(data))
        } else if data.len() >= 4 && &data[0..4] == b"\x7fELF" {
            elf::parse(data).or_else(|_| elf_legacy::parse(data))
        } else {
            raw::parse(data, raw_base)
        }
    }

    pub fn section_at(&self, va: u64) -> Option<&Section> {
        self.sections
            .iter()
            .find(|s| va >= s.va && va < s.va + s.vsize)
    }

    pub fn read(&self, va: u64, n: usize) -> Option<Vec<u8>> {
        let s = self.section_at(va)?;
        if va + n as u64 > s.va + s.vsize {
            return None;
        }
        let off = (va - s.va) as usize;
        let mut out = vec![0u8; n];
        let avail = s.bytes.len().saturating_sub(off).min(n);
        out[..avail].copy_from_slice(&s.bytes[off..off + avail]);
        Some(out)
    }

    pub fn read_u64(&self, va: u64) -> Option<u64> {
        let b = self.read(va, 8)?;
        Some(u64::from_le_bytes(b.try_into().ok()?))
    }

    pub fn read_u32(&self, va: u64) -> Option<u32> {
        let b = self.read(va, 4)?;
        Some(u32::from_le_bytes(b.try_into().ok()?))
    }

    pub fn read_u16(&self, va: u64) -> Option<u16> {
        let b = self.read(va, 2)?;
        Some(u16::from_le_bytes(b.try_into().ok()?))
    }

    pub fn read_u8(&self, va: u64) -> Option<u8> {
        let b = self.read(va, 1)?;
        Some(b[0])
    }

    pub fn read_cstr(&self, va: u64, cap: usize) -> Option<String> {
        let s = self.section_at(va)?;
        let off = (va - s.va) as usize;
        let mut end = off;
        while end < s.bytes.len() && end - off < cap && s.bytes[end] != 0 {
            end += 1;
        }
        if end == off || end - off >= cap {
            return None;
        }
        Some(String::from_utf8_lossy(&s.bytes[off..end]).into_owned())
    }

    pub fn is_exec(&self, va: u64) -> bool {
        self.section_at(va).map(|s| s.flags.x).unwrap_or(false)
    }

    pub fn symbol_at(&self, va: u64) -> Option<&Symbol> {
        self.symbols.iter().find(|s| s.addr == va)
    }

    pub fn name_of(&self, va: u64) -> Option<String> {
        self.symbol_at(va).map(|s| s.name.clone())
    }

    pub fn code_starts(&self) -> Vec<(u64, Option<String>)> {
        let mut out = vec![(self.entry, self.name_of(self.entry))];
        for s in &self.symbols {
            if s.kind == SymKind::Func && s.addr != self.entry {
                out.push((s.addr, Some(s.name.clone())));
            }
        }
        out.sort_by_key(|(a, _)| *a);
        out.dedup_by_key(|(a, _)| *a);
        out
    }
}

fn rd16(data: &[u8], off: usize) -> Result<u16, String> {
    data.get(off..off + 2)
        .map(|b| u16::from_le_bytes([b[0], b[1]]))
        .ok_or_else(|| "truncated image".to_string())
}

fn rd32(data: &[u8], off: usize) -> Result<u32, String> {
    data.get(off..off + 4)
        .map(|b| u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
        .ok_or_else(|| "truncated image".to_string())
}

fn rd64(data: &[u8], off: usize) -> Result<u64, String> {
    data.get(off..off + 8)
        .map(|b| u64::from_le_bytes(b.try_into().unwrap()))
        .ok_or_else(|| "truncated image".to_string())
}

fn cstring(data: &[u8], off: usize, cap: usize) -> String {
    let mut end = off;
    while end < data.len() && end - off < cap && data[end] != 0 {
        end += 1;
    }
    String::from_utf8_lossy(&data[off.min(data.len())..end.min(data.len())]).into_owned()
}

#[cfg(test)]
mod tests {
    use super::{Binary, Format, SymKind};

    fn w16(b: &mut Vec<u8>, off: usize, v: u16) {
        b[off..off + 2].copy_from_slice(&v.to_le_bytes());
    }

    fn w32(b: &mut Vec<u8>, off: usize, v: u32) {
        b[off..off + 4].copy_from_slice(&v.to_le_bytes());
    }

    fn w64(b: &mut Vec<u8>, off: usize, v: u64) {
        b[off..off + 8].copy_from_slice(&v.to_le_bytes());
    }

    fn build_elf(code: &[u8], with_symbols: bool) -> Vec<u8> {
        let mut b = Vec::new();
        b.extend_from_slice(b"\x7fELF\x02\x01\x01\x00\x00\x00\x00\x00\x00\x00\x00\x00");
        b.extend_from_slice(&[0u8; 48]);
        w16(&mut b, 0x10, 0x0003);
        w16(&mut b, 0x12, 62);
        w32(&mut b, 0x14, 1);
        let phoff = 64u64;
        let code_off = 64 + 56;
        let mut shoff = 0u64;
        let mut tail = Vec::new();
        if with_symbols {
            shoff = (code_off + code.len() + 24 + 4) as u64;
            let symtab_off = code_off as u64 + code.len() as u64;
            let strtab_off = symtab_off + 24;
            tail.extend_from_slice(&1u32.to_le_bytes());
            tail.extend_from_slice(&[0x12u8, 0, 0, 0]);
            tail.extend_from_slice(&0x400000u64.to_le_bytes());
            tail.extend_from_slice(&(code.len() as u64).to_le_bytes());
            tail.extend_from_slice(b"\0fn\0");
            let mut sh0 = vec![0u8; 64];
            w32(&mut sh0, 4, 3);
            w64(&mut sh0, 24, strtab_off);
            w64(&mut sh0, 32, 4);
            w64(&mut sh0, 56, 4);
            let mut sh1 = vec![0u8; 64];
            w32(&mut sh1, 4, 2);
            w64(&mut sh1, 24, symtab_off);
            w64(&mut sh1, 32, 24);
            w32(&mut sh1, 40, 0);
            w64(&mut sh1, 56, 24);
            tail.extend_from_slice(&sh0);
            tail.extend_from_slice(&sh1);
        }
        w64(&mut b, 0x18, 0x400000);
        w64(&mut b, 0x20, phoff);
        w64(&mut b, 0x28, shoff);
        w16(&mut b, 0x34, 64);
        w16(&mut b, 0x36, 56);
        w16(&mut b, 0x38, 1);
        w16(&mut b, 0x3a, 64);
        w16(&mut b, 0x3c, if with_symbols { 2 } else { 0 });
        b.resize(120, 0);
        w64(&mut b, 0x40 + 0, 1);
        w32(&mut b, 0x40 + 4, 5);
        w64(&mut b, 0x40 + 8, code_off as u64);
        w64(&mut b, 0x40 + 16, 0x400000);
        w64(&mut b, 0x40 + 24, 0x400000);
        w64(&mut b, 0x40 + 32, code.len() as u64);
        w64(&mut b, 0x40 + 40, code.len() as u64);
        w64(&mut b, 0x40 + 48, 0x1000);
        b.extend_from_slice(code);
        b.extend_from_slice(&tail);
        b
    }

    fn build_pe(code: &[u8]) -> Vec<u8> {
        let mut b = Vec::new();
        b.extend_from_slice(b"MZ");
        b.extend_from_slice(&[0u8; 58]);
        b.resize(0x40, 0);
        w32(&mut b, 0x3c, 0x40);
        b.extend_from_slice(b"PE\0\0");
        let coff = b.len();
        b.extend_from_slice(&[0u8; 20]);
        w16(&mut b, coff, 0x8664);
        w16(&mut b, coff + 2, 1);
        w16(&mut b, coff + 16, 240);
        w16(&mut b, coff + 18, 0x22);
        let opt = b.len();
        b.extend_from_slice(&[0u8; 240]);
        w16(&mut b, opt, 0x20b);
        w32(&mut b, opt + 16, 0x1000);
        w64(&mut b, opt + 24, 0x140000000);
        let sect = opt + 240;
        b.extend_from_slice(b".text\0\0\0");
        b.extend_from_slice(&[0u8; 32]);
        let rawptr = sect + 40;
        w32(&mut b, sect + 8, code.len() as u32);
        w32(&mut b, sect + 12, 0x1000);
        w32(&mut b, sect + 16, code.len() as u32);
        w32(&mut b, sect + 20, rawptr as u32);
        w32(&mut b, sect + 36, 0x60000020);
        b.extend_from_slice(code);
        b
    }

    #[test]
    fn elf_minimal_parse() {
        let code = [0x90u8, 0xc3];
        let b = super::elf_legacy::parse(&build_elf(&code, false)).unwrap();
        assert_eq!(b.format, Format::Elf);
        assert_eq!(b.entry, 0x400000);
        assert_eq!(b.base, 0x400000);
        assert!(b.is_exec(0x400000));
        assert_eq!(b.read_u8(0x400000), Some(0x90));
        assert_eq!(b.read_u8(0x400002), None);
    }

    #[test]
    fn elf_symbols() {
        let code = [0x90u8, 0xc3];
        let b = super::elf_legacy::parse(&build_elf(&code, true)).unwrap();
        assert!(b
            .symbols
            .iter()
            .any(|s| s.name == "fn" && s.addr == 0x400000 && s.kind == SymKind::Func));
    }

    #[test]
    fn pe_minimal_parse() {
        let code = [0x48u8, 0x89, 0xe5, 0xc3];
        let b = super::pe_legacy::parse(&build_pe(&code)).unwrap();
        assert_eq!(b.format, Format::Pe);
        assert_eq!(b.entry, 0x140001000);
        assert_eq!(b.base, 0x140000000);
        assert!(b.is_exec(0x140001000));
        assert_eq!(b.read(0x140001000, 4), Some(code.to_vec()));
        let sec = b.section_at(0x140001000).unwrap();
        assert_eq!(sec.name, ".text");
        assert!(sec.flags.x);
    }

    #[test]
    fn raw_parse_with_base() {
        let data = [0xccu8, 0xcc];
        let b = super::raw::parse(&data, 0x770000).unwrap();
        assert_eq!(b.format, Format::Raw);
        assert_eq!(b.entry, 0x770000);
        assert_eq!(b.read_u8(0x770001), Some(0xcc));
        assert!(b.code_starts().contains(&(0x770000, None)));
    }

    #[test]
    fn detect_by_magic() {
        let b = Binary::from_bytes(&build_elf(&[0xc3], false), 0).unwrap();
        assert_eq!(b.format, Format::Elf);
        let b = Binary::from_bytes(&build_pe(&[0xc3]), 0).unwrap();
        assert_eq!(b.format, Format::Pe);
        let b = Binary::from_bytes(&[0x90, 0xc3], 0x100).unwrap();
        assert_eq!(b.format, Format::Raw);
        assert_eq!(b.entry, 0x100);
    }

    #[test]
    fn truncated_inputs_error() {
        assert!(super::elf_legacy::parse(b"\x7fELF").is_err());
        assert!(super::pe_legacy::parse(b"MZ").is_err());
        assert!(super::raw::parse(&[], 0).is_err());
    }
}
