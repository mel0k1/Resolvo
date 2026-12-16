use crate::core::*;

struct Rex {
    w: bool,
    r: bool,
    x: bool,
    b: bool,
    present: bool,
}

fn reg_full(bits: u8, ext: bool, size: u8) -> Reg {
    Reg::new(bits | if ext { 8 } else { 0 }, size)
}

fn reg_byte(bits: u8, rex_present: bool, ext: bool) -> Reg {
    let slot = bits | if ext { 8 } else { 0 };
    if !rex_present && (4..8).contains(&slot) {
        Reg::high(slot - 4)
    } else {
        Reg::new(slot, 1)
    }
}

fn rd_u8(b: &[u8], p: usize) -> Option<u8> {
    b.get(p).copied()
}

fn rd_i8(b: &[u8], p: usize) -> Option<i64> {
    b.get(p).map(|v| *v as i8 as i64)
}

fn rd_i32(b: &[u8], p: usize) -> Option<i64> {
    b.get(p..p + 4)
        .map(|s| i32::from_le_bytes(s.try_into().unwrap()) as i64)
}

fn rd_u64(b: &[u8], p: usize) -> Option<i64> {
    b.get(p..p + 8)
        .map(|s| u64::from_le_bytes(s.try_into().unwrap()) as i64)
}

fn bad(addr: u64, len: u32) -> Insn {
    Insn {
        addr,
        len: len.max(1),
        kind: InsnKind::Bad,
        ops: Vec::new(),
        rep: false,
        repne: false,
    }
}

fn alu_kind(op: u8) -> InsnKind {
    match op {
        0 => InsnKind::Add,
        1 => InsnKind::Or,
        2 => InsnKind::Adc,
        3 => InsnKind::Sbb,
        4 => InsnKind::And,
        5 => InsnKind::Sub,
        6 => InsnKind::Xor,
        _ => InsnKind::Cmp,
    }
}

fn shift_kind(op: u8) -> InsnKind {
    match op {
        0 => InsnKind::Rol,
        1 => InsnKind::Ror,
        2 | 4 | 6 => InsnKind::Shl,
        3 | 5 => InsnKind::Shr,
        _ => InsnKind::Sar,
    }
}

fn mem_operand(
    b: &[u8],
    p: &mut usize,
    modm: u8,
    rm: u8,
    rex: &Rex,
    size: u8,
) -> Option<MemOperand> {
    if modm == 3 {
        return None;
    }
    *p += 1;
    if rm == 4 {
        let sib = rd_u8(b, *p)?;
        *p += 1;
        let scale = 1u8 << (sib >> 6);
        let idx = (sib >> 3) & 7;
        let base_bits = sib & 7;
        let index = if idx == 4 && !rex.x {
            None
        } else {
            Some(reg_full(idx, rex.x, 8))
        };
        let (base, disp) = if base_bits == 5 && modm == 0 {
            let d = rd_i32(b, *p)?;
            *p += 4;
            (None, d)
        } else {
            let base = Some(reg_full(base_bits, rex.b, 8));
            let d = match modm {
                1 => {
                    let v = rd_i8(b, *p)?;
                    *p += 1;
                    v
                }
                2 => {
                    let v = rd_i32(b, *p)?;
                    *p += 4;
                    v
                }
                _ => 0,
            };
            (base, d)
        };
        Some(MemOperand {
            base,
            index,
            scale,
            disp,
            size,
        })
    } else if rm == 5 && modm == 0 {
        let d = rd_i32(b, *p)?;
        *p += 4;
        Some(MemOperand {
            base: Some(Reg::rip()),
            index: None,
            scale: 1,
            disp: d,
            size,
        })
    } else {
        let base = Some(reg_full(rm, rex.b, 8));
        let disp = match modm {
            1 => {
                let v = rd_i8(b, *p)?;
                *p += 1;
                v
            }
            2 => {
                let v = rd_i32(b, *p)?;
                *p += 4;
                v
            }
            _ => 0,
        };
        Some(MemOperand {
            base,
            index: None,
            scale: 1,
            disp,
            size,
        })
    }
}

pub fn decode(bytes: &[u8], addr: u64) -> Insn {
    let n = bytes.len();
    if n == 0 {
        return bad(addr, 1);
    }
    let mut p = 0usize;
    let mut rex = Rex {
        w: false,
        r: false,
        x: false,
        b: false,
        present: false,
    };
    let mut opsz = 4u8;
    let mut rep = false;
    let mut repne = false;
    let mut pref: u32 = 0;
    while p < n && pref < 16 {
        match bytes[p] {
            0x66 => {
                opsz = 2;
                pref += 1;
                p += 1;
            }
            0x67 | 0xF0 | 0x2E | 0x3E | 0x26 | 0x36 | 0x64 | 0x65 => {
                pref += 1;
                p += 1;
            }
            0xF2 => {
                repne = true;
                pref += 1;
                p += 1;
            }
            0xF3 => {
                rep = true;
                pref += 1;
                p += 1;
            }
            0x40..=0x4F => {
                rex = Rex {
                    w: bytes[p] & 8 != 0,
                    r: bytes[p] & 4 != 0,
                    x: bytes[p] & 2 != 0,
                    b: bytes[p] & 1 != 0,
                    present: true,
                };
                pref += 1;
                p += 1;
            }
            _ => break,
        }
    }
    if p >= n {
        return bad(addr, p as u32);
    }
    let s = if rex.w { 8 } else { opsz };
    let op = bytes[p];
    p += 1;
    let end_of = |p: usize| addr + p as u64;

    if op == 0xC4 || op == 0xC5 {
        return decode_vex(bytes, addr, p, op);
    }

    if op == 0x0F {
        if p >= n {
            return bad(addr, p as u32);
        }
        let op2 = bytes[p];
        p += 1;
        match op2 {
            0x05 => {
                return Insn {
                    addr,
                    len: p as u32,
                    kind: InsnKind::Syscall,
                    ops: vec![],
                    rep: false,
                    repne: false,
                }
            }
            0x0B => {
                return Insn {
                    addr,
                    len: p as u32,
                    kind: InsnKind::Ud2,
                    ops: vec![],
                    rep: false,
                    repne: false,
                }
            }
            0x1E => {
                let (m, _, rm) = match read_mrm(bytes, p) {
                    Some(v) => v,
                    None => return bad(addr, p as u32),
                };
                if m != 3 {
                    let sz = if rep { 8 } else { 4 };
                    if mem_operand(bytes, &mut p, m, rm, &rex, sz).is_none() {
                        return bad(addr, p as u32);
                    }
                } else {
                    p += 1;
                }
                return Insn {
                    addr,
                    len: p as u32,
                    kind: InsnKind::Endbr,
                    ops: vec![],
                    rep: false,
                    repne: false,
                };
            }
            0x1F => {
                let (m, _, rm) = match read_mrm(bytes, p) {
                    Some(v) => v,
                    None => return bad(addr, p as u32),
                };
                if mem_operand(bytes, &mut p, m, rm, &rex, 4).is_none() {
                    return bad(addr, p as u32);
                }
                return Insn {
                    addr,
                    len: p as u32,
                    kind: InsnKind::Nop,
                    ops: vec![],
                    rep: false,
                    repne: false,
                };
            }
            0x31 => {
                return Insn {
                    addr,
                    len: p as u32,
                    kind: InsnKind::Rdtsc,
                    ops: vec![],
                    rep: false,
                    repne: false,
                }
            }
            0xA2 => {
                return Insn {
                    addr,
                    len: p as u32,
                    kind: InsnKind::Cpuid,
                    ops: vec![],
                    rep: false,
                    repne: false,
                }
            }
            0xAE => {
                let (m, _, _) = match read_mrm(bytes, p) {
                    Some(v) => v,
                    None => return bad(addr, p as u32),
                };
                p += 1;
                if m == 3 || rep || repne {
                    return Insn {
                        addr,
                        len: p as u32,
                        kind: InsnKind::Fence,
                        ops: vec![],
                        rep: false,
                        repne: false,
                    };
                }
                return bad(addr, p as u32);
            }
            0x40..=0x4F => {
                let cond = Cond::from_code(op2 & 0xF);
                let (m, rg, rm) = match read_mrm(bytes, p) {
                    Some(v) => v,
                    None => return bad(addr, p as u32),
                };
                let dst = reg_full(rg, rex.r, s);
                let src = if m == 3 {
                    p += 1;
                    Operand::Reg(reg_full(rm, rex.b, s))
                } else {
                    match mem_operand(bytes, &mut p, m, rm, &rex, s) {
                        Some(mem) => Operand::Mem(mem),
                        None => return bad(addr, p as u32),
                    }
                };
                return Insn {
                    addr,
                    len: p as u32,
                    kind: InsnKind::Cmov(cond),
                    ops: vec![Operand::Reg(dst), src],
                    rep: false,
                    repne: false,
                };
            }
            0x80..=0x8F => {
                let cond = Cond::from_code(op2 & 0xF);
                let rel = match rd_i32(bytes, p) {
                    Some(v) => v,
                    None => return bad(addr, p as u32),
                };
                p += 4;
                let target = end_of(p).wrapping_add(rel as u64);
                return Insn {
                    addr,
                    len: p as u32,
                    kind: InsnKind::Jcc(cond),
                    ops: vec![Operand::Imm(target as i64)],
                    rep: false,
                    repne: false,
                };
            }
            0x90..=0x9F => {
                let cond = Cond::from_code(op2 & 0xF);
                let (m, _, rm) = match read_mrm(bytes, p) {
                    Some(v) => v,
                    None => return bad(addr, p as u32),
                };
                let dst = if m == 3 {
                    p += 1;
                    Operand::Reg(reg_byte(rm, rex.present, rex.b))
                } else {
                    match mem_operand(bytes, &mut p, m, rm, &rex, 1) {
                        Some(mem) => Operand::Mem(mem),
                        None => return bad(addr, p as u32),
                    }
                };
                return Insn {
                    addr,
                    len: p as u32,
                    kind: InsnKind::Setcc(cond),
                    ops: vec![dst],
                    rep: false,
                    repne: false,
                };
            }
            0xA3 | 0xAB | 0xB3 | 0xBB => {
                let kind = match op2 {
                    0xA3 => InsnKind::Bt,
                    0xAB => InsnKind::Bts,
                    0xB3 => InsnKind::Btr,
                    _ => InsnKind::Btc,
                };
                let (m, rg, rm) = match read_mrm(bytes, p) {
                    Some(v) => v,
                    None => return bad(addr, p as u32),
                };
                let src = Operand::Reg(reg_full(rg, rex.r, s));
                let dst = if m == 3 {
                    p += 1;
                    Operand::Reg(reg_full(rm, rex.b, s))
                } else {
                    match mem_operand(bytes, &mut p, m, rm, &rex, 4) {
                        Some(mem) => Operand::Mem(mem),
                        None => return bad(addr, p as u32),
                    }
                };
                return Insn {
                    addr,
                    len: p as u32,
                    kind,
                    ops: vec![dst, src],
                    rep: false,
                    repne: false,
                };
            }
            0xAF => {
                let (m, rg, rm) = match read_mrm(bytes, p) {
                    Some(v) => v,
                    None => return bad(addr, p as u32),
                };
                let dst = reg_full(rg, rex.r, s);
                let src = if m == 3 {
                    p += 1;
                    Operand::Reg(reg_full(rm, rex.b, s))
                } else {
                    match mem_operand(bytes, &mut p, m, rm, &rex, s) {
                        Some(mem) => Operand::Mem(mem),
                        None => return bad(addr, p as u32),
                    }
                };
                return Insn {
                    addr,
                    len: p as u32,
                    kind: InsnKind::Imul,
                    ops: vec![Operand::Reg(dst), src],
                    rep: false,
                    repne: false,
                };
            }
            0x10 | 0x11 | 0x28 | 0x29 => {
                let load = op2 == 0x10 || op2 == 0x28;
                let kind = if op2 == 0x28 || op2 == 0x29 {
                    if opsz == 2 {
                        InsnKind::Movapd
                    } else {
                        InsnKind::Movaps
                    }
                } else if rep {
                    InsnKind::Movss
                } else if repne {
                    InsnKind::Movsd
                } else if opsz == 2 {
                    InsnKind::Movupd
                } else {
                    InsnKind::Movups
                };
                let msize = match kind {
                    InsnKind::Movss => 4,
                    InsnKind::Movsd => 8,
                    _ => 16,
                };
                let (m, rg, rm) = match read_mrm(bytes, p) {
                    Some(v) => v,
                    None => return bad(addr, p as u32),
                };
                let (dst, src) = if load {
                    let d = xmm_reg(rg, rex.r);
                    let s = if m == 3 {
                        p += 1;
                        Operand::Reg(xmm_reg(rm, rex.b))
                    } else {
                        match mem_operand(bytes, &mut p, m, rm, &rex, msize) {
                            Some(mem) => Operand::Mem(mem),
                            None => return bad(addr, p as u32),
                        }
                    };
                    (Operand::Reg(d), s)
                } else {
                    let s = xmm_reg(rg, rex.r);
                    let d = if m == 3 {
                        p += 1;
                        Operand::Reg(xmm_reg(rm, rex.b))
                    } else {
                        match mem_operand(bytes, &mut p, m, rm, &rex, msize) {
                            Some(mem) => Operand::Mem(mem),
                            None => return bad(addr, p as u32),
                        }
                    };
                    (d, Operand::Reg(s))
                };
                return Insn {
                    addr,
                    len: p as u32,
                    kind,
                    ops: vec![dst, src],
                    rep: false,
                    repne: false,
                };
            }
            0x57 | 0xEF => {
                let kind = if op2 == 0x57 {
                    InsnKind::Xorps
                } else {
                    InsnKind::Pxor
                };
                let (m, rg, rm) = match read_mrm(bytes, p) {
                    Some(v) => v,
                    None => return bad(addr, p as u32),
                };
                let d = Operand::Reg(xmm_reg(rg, rex.r));
                let s = if m == 3 {
                    p += 1;
                    Operand::Reg(xmm_reg(rm, rex.b))
                } else {
                    match mem_operand(bytes, &mut p, m, rm, &rex, 16) {
                        Some(mem) => Operand::Mem(mem),
                        None => return bad(addr, p as u32),
                    }
                };
                return Insn {
                    addr,
                    len: p as u32,
                    kind,
                    ops: vec![d, s],
                    rep: false,
                    repne: false,
                };
            }
            0x2E | 0x2F | 0x58 | 0x59 | 0x5C | 0x5E => {
                let stem = match op2 {
                    0x58 => "add",
                    0x59 => "mul",
                    0x5C => "sub",
                    0x5E => "div",
                    0x2E => "ucomis",
                    _ => "comis",
                };
                let scalar = if op2 >= 0x58 {
                    rep || repne
                } else {
                    repne || opsz == 2
                };
                let mnem = if op2 >= 0x58 {
                    match (rep, repne, opsz == 2) {
                        (true, _, _) => format!("{stem}ss"),
                        (_, true, _) => format!("{stem}sd"),
                        (_, _, true) => format!("{stem}pd"),
                        _ => format!("{stem}ps"),
                    }
                } else if opsz == 2 || repne {
                    format!("{stem}d")
                } else {
                    format!("{stem}s")
                };
                let msize = if op2 >= 0x58 {
                    if repne {
                        8
                    } else if rep {
                        4
                    } else {
                        16
                    }
                } else if scalar {
                    8
                } else {
                    4
                };
                let (m, rg, rm) = match read_mrm(bytes, p) {
                    Some(v) => v,
                    None => return bad(addr, p as u32),
                };
                let d = Operand::Reg(xmm_reg(rg, rex.r));
                let s = if m == 3 {
                    p += 1;
                    Operand::Reg(xmm_reg(rm, rex.b))
                } else {
                    match mem_operand(bytes, &mut p, m, rm, &rex, msize) {
                        Some(mem) => Operand::Mem(mem),
                        None => return bad(addr, p as u32),
                    }
                };
                return Insn {
                    addr,
                    len: p as u32,
                    kind: InsnKind::Sse(mnem),
                    ops: vec![d, s],
                    rep: false,
                    repne: false,
                };
            }
            0xB6 | 0xB7 | 0xBE | 0xBF => {
                let srcsize = if op2 == 0xB6 || op2 == 0xBE { 1 } else { 2 };
                let kind = if op2 == 0xB6 || op2 == 0xB7 {
                    InsnKind::Movzx
                } else {
                    InsnKind::Movsx
                };
                let (m, rg, rm) = match read_mrm(bytes, p) {
                    Some(v) => v,
                    None => return bad(addr, p as u32),
                };
                let dst = reg_full(rg, rex.r, s);
                let src = if m == 3 {
                    p += 1;
                    if srcsize == 1 {
                        Operand::Reg(reg_byte(rm, rex.present, rex.b))
                    } else {
                        Operand::Reg(reg_full(rm, rex.b, 2))
                    }
                } else {
                    match mem_operand(bytes, &mut p, m, rm, &rex, srcsize) {
                        Some(mem) => Operand::Mem(mem),
                        None => return bad(addr, p as u32),
                    }
                };
                return Insn {
                    addr,
                    len: p as u32,
                    kind,
                    ops: vec![Operand::Reg(dst), src],
                    rep: false,
                    repne: false,
                };
            }
            0xBA => {
                let (m, rg, rm) = match read_mrm(bytes, p) {
                    Some(v) => v,
                    None => return bad(addr, p as u32),
                };
                let kind = match rg {
                    4 => InsnKind::Bt,
                    5 => InsnKind::Bts,
                    6 => InsnKind::Btr,
                    7 => InsnKind::Btc,
                    _ => return bad(addr, p as u32),
                };
                let dst = if m == 3 {
                    p += 1;
                    Operand::Reg(reg_full(rm, rex.b, s))
                } else {
                    match mem_operand(bytes, &mut p, m, rm, &rex, s) {
                        Some(mem) => Operand::Mem(mem),
                        None => return bad(addr, p as u32),
                    }
                };
                let imm = match rd_u8(bytes, p) {
                    Some(v) => v as i64,
                    None => return bad(addr, p as u32),
                };
                p += 1;
                return Insn {
                    addr,
                    len: p as u32,
                    kind,
                    ops: vec![dst, Operand::Imm(imm)],
                    rep: false,
                    repne: false,
                };
            }
            0xA4 | 0xA5 | 0xAC | 0xAD => {
                let kind = if op2 == 0xA4 || op2 == 0xA5 {
                    InsnKind::Shld
                } else {
                    InsnKind::Shrd
                };
                let (m, rg, rm) = match read_mrm(bytes, p) {
                    Some(v) => v,
                    None => return bad(addr, p as u32),
                };
                let mid = reg_full(rg, rex.r, s);
                let dst = if m == 3 {
                    p += 1;
                    Operand::Reg(reg_full(rm, rex.b, s))
                } else {
                    match mem_operand(bytes, &mut p, m, rm, &rex, s) {
                        Some(mem) => Operand::Mem(mem),
                        None => return bad(addr, p as u32),
                    }
                };
                let cnt = if op2 == 0xA4 || op2 == 0xAC {
                    let v = match rd_u8(bytes, p) {
                        Some(x) => x as i64,
                        None => return bad(addr, p as u32),
                    };
                    p += 1;
                    Operand::Imm(v)
                } else {
                    Operand::Reg(Reg::new(1, 1))
                };
                return Insn {
                    addr,
                    len: p as u32,
                    kind,
                    ops: vec![dst, Operand::Reg(mid), cnt],
                    rep: false,
                    repne: false,
                };
            }
            0xC0 | 0xC1 => {
                let (m, rg, rm) = match read_mrm(bytes, p) {
                    Some(v) => v,
                    None => return bad(addr, p as u32),
                };
                let dst = if m == 3 {
                    p += 1;
                    Operand::Reg(reg_full(rm, rex.b, s))
                } else {
                    match mem_operand(bytes, &mut p, m, rm, &rex, s) {
                        Some(mem) => Operand::Mem(mem),
                        None => return bad(addr, p as u32),
                    }
                };
                let src = if m == 3 {
                    p += 1;
                    Operand::Reg(reg_full(rg, rex.r, s))
                } else {
                    match mem_operand(bytes, &mut p, m, rm, &rex, s) {
                        Some(mem) => Operand::Mem(mem),
                        None => return bad(addr, p as u32),
                    }
                };
                return Insn {
                    addr,
                    len: p as u32,
                    kind: InsnKind::Xadd,
                    ops: vec![dst, src],
                    rep: false,
                    repne: false,
                };
            }
            0xC8..=0xCF => {
                let r = reg_full(op2 & 7, rex.b, s);
                return Insn {
                    addr,
                    len: p as u32,
                    kind: InsnKind::Bswap,
                    ops: vec![Operand::Reg(r)],
                    rep: false,
                    repne: false,
                };
            }
            _ => return bad(addr, p as u32),
        }
    }

    let kind_ops: Option<(InsnKind, Vec<Operand>)> = match op {
        0x90 if rep => Some((InsnKind::Nop, vec![])),
        0x90 => Some((InsnKind::Nop, vec![])),
        0x91..=0x97 => {
            let r = reg_full(op & 7, rex.b, 8);
            Some((
                InsnKind::Xchg,
                vec![Operand::Reg(Reg::new(0, 8)), Operand::Reg(r)],
            ))
        }
        0x50..=0x57 => {
            let r = reg_full(op & 7, rex.b, 8);
            Some((InsnKind::Push, vec![Operand::Reg(r)]))
        }
        0x58..=0x5F => {
            let r = reg_full(op & 7, rex.b, 8);
            Some((InsnKind::Pop, vec![Operand::Reg(r)]))
        }
        0x63 => {
            let (m, rg, rm) = match read_mrm(bytes, p) {
                Some(v) => v,
                None => return bad(addr, p as u32),
            };
            let dst = reg_full(rg, rex.r, s);
            let src = if m == 3 {
                p += 1;
                Operand::Reg(reg_full(rm, rex.b, 4))
            } else {
                match mem_operand(bytes, &mut p, m, rm, &rex, 4) {
                    Some(mem) => Operand::Mem(mem),
                    None => return bad(addr, p as u32),
                }
            };
            Some((InsnKind::Movsxd, vec![Operand::Reg(dst), src]))
        }
        0x68 => {
            let imm = match rd_i32(bytes, p) {
                Some(v) => v,
                None => return bad(addr, p as u32),
            };
            p += 4;
            Some((InsnKind::Push, vec![Operand::Imm(imm)]))
        }
        0x6A => {
            let imm = match rd_i8(bytes, p) {
                Some(v) => v,
                None => return bad(addr, p as u32),
            };
            p += 1;
            Some((InsnKind::Push, vec![Operand::Imm(imm)]))
        }
        0x69 | 0x6B => {
            let (m, rg, rm) = match read_mrm(bytes, p) {
                Some(v) => v,
                None => return bad(addr, p as u32),
            };
            let dst = reg_full(rg, rex.r, s);
            let src = if m == 3 {
                p += 1;
                Operand::Reg(reg_full(rm, rex.b, s))
            } else {
                match mem_operand(bytes, &mut p, m, rm, &rex, s) {
                    Some(mem) => Operand::Mem(mem),
                    None => return bad(addr, p as u32),
                }
            };
            let imm = if op == 0x69 {
                match rd_i32(bytes, p) {
                    Some(v) => {
                        p += 4;
                        v
                    }
                    None => return bad(addr, p as u32),
                }
            } else {
                match rd_i8(bytes, p) {
                    Some(v) => {
                        p += 1;
                        v
                    }
                    None => return bad(addr, p as u32),
                }
            };
            Some((
                InsnKind::Imul,
                vec![Operand::Reg(dst), src, Operand::Imm(imm)],
            ))
        }
        0x70..=0x7F => {
            let rel = match rd_i8(bytes, p) {
                Some(v) => v,
                None => return bad(addr, p as u32),
            };
            p += 1;
            let target = end_of(p).wrapping_add(rel as u64);
            Some((
                InsnKind::Jcc(Cond::from_code(op & 0xF)),
                vec![Operand::Imm(target as i64)],
            ))
        }
        0x80 | 0x81 | 0x83 => {
            let (m, rg, rm) = match read_mrm(bytes, p) {
                Some(v) => v,
                None => return bad(addr, p as u32),
            };
            let dst = if m == 3 {
                p += 1;
                if op == 0x80 {
                    Operand::Reg(reg_byte(rm, rex.present, rex.b))
                } else {
                    Operand::Reg(reg_full(rm, rex.b, s))
                }
            } else {
                let size = if op == 0x80 { 1 } else { s };
                match mem_operand(bytes, &mut p, m, rm, &rex, size) {
                    Some(mem) => Operand::Mem(mem),
                    None => return bad(addr, p as u32),
                }
            };
            let imm = match op {
                0x80 => {
                    let v = match rd_u8(bytes, p) {
                        Some(x) => x as i64,
                        None => return bad(addr, p as u32),
                    };
                    p += 1;
                    v
                }
                0x81 => {
                    let v = match rd_i32(bytes, p) {
                        Some(x) => x,
                        None => return bad(addr, p as u32),
                    };
                    p += 4;
                    v
                }
                _ => {
                    let v = match rd_i8(bytes, p) {
                        Some(x) => x,
                        None => return bad(addr, p as u32),
                    };
                    p += 1;
                    v
                }
            };
            Some((alu_kind(rg), vec![dst, Operand::Imm(imm)]))
        }
        0x84 | 0x85 => {
            let sz = if op == 0x84 { 1 } else { s };
            let (m, rg, rm) = match read_mrm(bytes, p) {
                Some(v) => v,
                None => return bad(addr, p as u32),
            };
            let src = Operand::Reg(if sz == 1 {
                reg_byte(rg, rex.present, rex.r)
            } else {
                reg_full(rg, rex.r, sz)
            });
            let dst = if m == 3 {
                p += 1;
                Operand::Reg(if sz == 1 {
                    reg_byte(rm, rex.present, rex.b)
                } else {
                    reg_full(rm, rex.b, sz)
                })
            } else {
                match mem_operand(bytes, &mut p, m, rm, &rex, sz) {
                    Some(mem) => Operand::Mem(mem),
                    None => return bad(addr, p as u32),
                }
            };
            Some((InsnKind::Test, vec![dst, src]))
        }
        0x86 | 0x87 => {
            let sz = if op == 0x86 { 1 } else { s };
            let (m, rg, rm) = match read_mrm(bytes, p) {
                Some(v) => v,
                None => return bad(addr, p as u32),
            };
            let rg_reg = if sz == 1 {
                reg_byte(rg, rex.present, rex.r)
            } else {
                reg_full(rg, rex.r, sz)
            };
            let rmo = if m == 3 {
                p += 1;
                Operand::Reg(if sz == 1 {
                    reg_byte(rm, rex.present, rex.b)
                } else {
                    reg_full(rm, rex.b, sz)
                })
            } else {
                match mem_operand(bytes, &mut p, m, rm, &rex, sz) {
                    Some(mem) => Operand::Mem(mem),
                    None => return bad(addr, p as u32),
                }
            };
            Some((InsnKind::Xchg, vec![rmo, Operand::Reg(rg_reg)]))
        }
        0x88..=0x8B => {
            let sz = if op == 0x88 || op == 0x8A { 1 } else { s };
            let (m, rg, rm) = match read_mrm(bytes, p) {
                Some(v) => v,
                None => return bad(addr, p as u32),
            };
            let rg_reg = if sz == 1 {
                reg_byte(rg, rex.present, rex.r)
            } else {
                reg_full(rg, rex.r, sz)
            };
            let rmo = if m == 3 {
                p += 1;
                Operand::Reg(if sz == 1 {
                    reg_byte(rm, rex.present, rex.b)
                } else {
                    reg_full(rm, rex.b, sz)
                })
            } else {
                match mem_operand(bytes, &mut p, m, rm, &rex, sz) {
                    Some(mem) => Operand::Mem(mem),
                    None => return bad(addr, p as u32),
                }
            };
            let (dst, src) = if op == 0x88 || op == 0x89 {
                (rmo, Operand::Reg(rg_reg))
            } else {
                (Operand::Reg(rg_reg), rmo)
            };
            Some((InsnKind::Mov, vec![dst, src]))
        }
        0x8D => {
            let (m, rg, rm) = match read_mrm(bytes, p) {
                Some(v) => v,
                None => return bad(addr, p as u32),
            };
            let dst = reg_full(rg, rex.r, s);
            if m == 3 {
                return bad(addr, p as u32);
            }
            let mem = match mem_operand(bytes, &mut p, m, rm, &rex, 8) {
                Some(mem) => mem,
                None => return bad(addr, p as u32),
            };
            Some((InsnKind::Lea, vec![Operand::Reg(dst), Operand::Mem(mem)]))
        }
        0x8F => {
            let (m, _, rm) = match read_mrm(bytes, p) {
                Some(v) => v,
                None => return bad(addr, p as u32),
            };
            let dst = if m == 3 {
                p += 1;
                Operand::Reg(reg_full(rm, rex.b, 8))
            } else {
                match mem_operand(bytes, &mut p, m, rm, &rex, 8) {
                    Some(mem) => Operand::Mem(mem),
                    None => return bad(addr, p as u32),
                }
            };
            Some((InsnKind::Pop, vec![dst]))
        }
        0x98 => {
            let kind = if rex.w {
                InsnKind::Cdqe
            } else {
                InsnKind::Cwde
            };
            Some((kind, vec![]))
        }
        0x99 => {
            let kind = if rex.w { InsnKind::Cqo } else { InsnKind::Cdq };
            Some((kind, vec![]))
        }
        0x9C => Some((InsnKind::Pushf, vec![])),
        0x9D => Some((InsnKind::Popf, vec![])),
        0xA8 => {
            let imm = match rd_u8(bytes, p) {
                Some(v) => v as i64,
                None => return bad(addr, p as u32),
            };
            p += 1;
            Some((
                InsnKind::Test,
                vec![Operand::Reg(Reg::new(0, 1)), Operand::Imm(imm)],
            ))
        }
        0xA9 => {
            let imm = match rd_i32(bytes, p) {
                Some(v) => v,
                None => return bad(addr, p as u32),
            };
            p += 4;
            Some((
                InsnKind::Test,
                vec![Operand::Reg(Reg::new(0, s)), Operand::Imm(imm)],
            ))
        }
        0xA4..=0xA7 | 0xAA..=0xAF => {
            let size = match op {
                0xA4 | 0xA6 | 0xAA | 0xAE => 1,
                _ => s,
            };
            let kind = match op {
                0xA4 | 0xA5 => InsnKind::Movs,
                0xA6 | 0xA7 => InsnKind::Cmps,
                0xAA | 0xAB => InsnKind::Stos,
                0xAC | 0xAD => InsnKind::Lods,
                _ => InsnKind::Scas,
            };
            Some((kind, vec![Operand::Imm(size as i64)]))
        }
        0xB0..=0xB7 => {
            let imm = match rd_u8(bytes, p) {
                Some(v) => v as i64,
                None => return bad(addr, p as u32),
            };
            p += 1;
            let r = reg_byte(op & 7, rex.present, rex.b);
            Some((InsnKind::Mov, vec![Operand::Reg(r), Operand::Imm(imm)]))
        }
        0xB8..=0xBF => {
            let r = reg_full(op & 7, rex.b, s);
            let imm = if s == 8 {
                match rd_u64(bytes, p) {
                    Some(v) => {
                        p += 8;
                        v
                    }
                    None => return bad(addr, p as u32),
                }
            } else {
                match rd_i32(bytes, p) {
                    Some(v) => {
                        p += 4;
                        v
                    }
                    None => return bad(addr, p as u32),
                }
            };
            Some((InsnKind::Mov, vec![Operand::Reg(r), Operand::Imm(imm)]))
        }
        0xC0 | 0xC1 | 0xD0 | 0xD1 | 0xD2 | 0xD3 => {
            let sz = match op {
                0xC0 | 0xD0 | 0xD2 => 1,
                _ => s,
            };
            let (m, rg, rm) = match read_mrm(bytes, p) {
                Some(v) => v,
                None => return bad(addr, p as u32),
            };
            let dst = if m == 3 {
                p += 1;
                Operand::Reg(if sz == 1 {
                    reg_byte(rm, rex.present, rex.b)
                } else {
                    reg_full(rm, rex.b, sz)
                })
            } else {
                match mem_operand(bytes, &mut p, m, rm, &rex, sz) {
                    Some(mem) => Operand::Mem(mem),
                    None => return bad(addr, p as u32),
                }
            };
            let cnt = match op {
                0xC0 | 0xC1 => {
                    let v = match rd_u8(bytes, p) {
                        Some(x) => x as i64,
                        None => return bad(addr, p as u32),
                    };
                    p += 1;
                    Operand::Imm(v)
                }
                0xD2 | 0xD3 => Operand::Reg(Reg::new(1, 1)),
                _ => Operand::Imm(1),
            };
            Some((shift_kind(rg), vec![dst, cnt]))
        }
        0xC2 => {
            let imm = match rd_u8(bytes, p) {
                Some(v) => v as i64,
                None => return bad(addr, p as u32),
            };
            p += 1;
            Some((InsnKind::RetImm, vec![Operand::Imm(imm)]))
        }
        0xC3 => Some((InsnKind::Ret, vec![])),
        0xC6 | 0xC7 => {
            let sz = if op == 0xC6 { 1 } else { s };
            let (m, _, rm) = match read_mrm(bytes, p) {
                Some(v) => v,
                None => return bad(addr, p as u32),
            };
            let dst = if m == 3 {
                p += 1;
                Operand::Reg(if sz == 1 {
                    reg_byte(rm, rex.present, rex.b)
                } else {
                    reg_full(rm, rex.b, sz)
                })
            } else {
                match mem_operand(bytes, &mut p, m, rm, &rex, sz) {
                    Some(mem) => Operand::Mem(mem),
                    None => return bad(addr, p as u32),
                }
            };
            let imm = if sz == 1 {
                match rd_u8(bytes, p) {
                    Some(v) => v as i64,
                    None => return bad(addr, p as u32),
                }
            } else {
                match rd_i32(bytes, p) {
                    Some(v) => v,
                    None => return bad(addr, p as u32),
                }
            };
            let used = if sz == 1 {
                1
            } else {
                if s == 2 {
                    2
                } else {
                    4
                }
            };
            p += used;
            Some((InsnKind::Mov, vec![dst, Operand::Imm(imm)]))
        }
        0xC9 => Some((InsnKind::Leave, vec![])),
        0xCC => Some((InsnKind::Int3, vec![])),
        0xE0..=0xE3 => {
            let rel = match rd_i8(bytes, p) {
                Some(v) => v,
                None => return bad(addr, p as u32),
            };
            p += 1;
            let target = end_of(p).wrapping_add(rel as u64);
            let kind = match op {
                0xE0 => InsnKind::Loopne,
                0xE1 => InsnKind::Loope,
                0xE2 => InsnKind::Loop,
                _ => InsnKind::Jrcxz,
            };
            Some((kind, vec![Operand::Imm(target as i64)]))
        }
        0xE8 => {
            let rel = match rd_i32(bytes, p) {
                Some(v) => v,
                None => return bad(addr, p as u32),
            };
            p += 4;
            let target = end_of(p).wrapping_add(rel as u64);
            Some((InsnKind::Call, vec![Operand::Imm(target as i64)]))
        }
        0xE9 => {
            let rel = match rd_i32(bytes, p) {
                Some(v) => v,
                None => return bad(addr, p as u32),
            };
            p += 4;
            let target = end_of(p).wrapping_add(rel as u64);
            Some((InsnKind::Jmp, vec![Operand::Imm(target as i64)]))
        }
        0xEB => {
            let rel = match rd_i8(bytes, p) {
                Some(v) => v,
                None => return bad(addr, p as u32),
            };
            p += 1;
            let target = end_of(p).wrapping_add(rel as u64);
            Some((InsnKind::Jmp, vec![Operand::Imm(target as i64)]))
        }
        0xF6 | 0xF7 => {
            let sz = if op == 0xF6 { 1 } else { s };
            let (m, rg, rm) = match read_mrm(bytes, p) {
                Some(v) => v,
                None => return bad(addr, p as u32),
            };
            let dst = if m == 3 {
                p += 1;
                Operand::Reg(if sz == 1 {
                    reg_byte(rm, rex.present, rex.b)
                } else {
                    reg_full(rm, rex.b, sz)
                })
            } else {
                match mem_operand(bytes, &mut p, m, rm, &rex, sz) {
                    Some(mem) => Operand::Mem(mem),
                    None => return bad(addr, p as u32),
                }
            };
            match rg {
                0 | 1 => {
                    let imm = if sz == 1 {
                        match rd_u8(bytes, p) {
                            Some(v) => v as i64,
                            None => return bad(addr, p as u32),
                        }
                    } else {
                        match rd_i32(bytes, p) {
                            Some(v) => v,
                            None => return bad(addr, p as u32),
                        }
                    };
                    p += if sz == 1 { 1 } else { 4 };
                    Some((InsnKind::Test, vec![dst, Operand::Imm(imm)]))
                }
                2 => Some((InsnKind::Not, vec![dst])),
                3 => Some((InsnKind::Neg, vec![dst])),
                4 => Some((InsnKind::Mul, vec![dst])),
                5 => Some((InsnKind::Imul, vec![dst])),
                6 => Some((InsnKind::Div, vec![dst])),
                _ => Some((InsnKind::Idiv, vec![dst])),
            }
        }
        0xF8 => Some((InsnKind::Clc, vec![])),
        0xF9 => Some((InsnKind::Stc, vec![])),
        0xFA..=0xFD => Some((InsnKind::Fence, vec![])),
        0xFE => {
            let (m, rg, rm) = match read_mrm(bytes, p) {
                Some(v) => v,
                None => return bad(addr, p as u32),
            };
            let dst = if m == 3 {
                p += 1;
                Operand::Reg(reg_byte(rm, rex.present, rex.b))
            } else {
                match mem_operand(bytes, &mut p, m, rm, &rex, 1) {
                    Some(mem) => Operand::Mem(mem),
                    None => return bad(addr, p as u32),
                }
            };
            match rg {
                0 => Some((InsnKind::Inc, vec![dst])),
                1 => Some((InsnKind::Dec, vec![dst])),
                _ => return bad(addr, p as u32),
            }
        }
        0xFF => {
            let (m, rg, rm) = match read_mrm(bytes, p) {
                Some(v) => v,
                None => return bad(addr, p as u32),
            };
            let dst = if m == 3 {
                p += 1;
                Operand::Reg(reg_full(rm, rex.b, s))
            } else {
                match mem_operand(bytes, &mut p, m, rm, &rex, s) {
                    Some(mem) => Operand::Mem(mem),
                    None => return bad(addr, p as u32),
                }
            };
            match rg {
                0 => Some((InsnKind::Inc, vec![dst])),
                1 => Some((InsnKind::Dec, vec![dst])),
                2 => Some((InsnKind::Call, vec![wide(dst)])),
                4 => Some((InsnKind::Jmp, vec![wide(dst)])),
                6 => Some((InsnKind::Push, vec![wide(dst)])),
                _ => return bad(addr, p as u32),
            }
        }
        0x00..=0x3F => {
            if (op & 7) >= 6 || matches!(op, 0x27 | 0x2F | 0x37 | 0x3F) {
                return bad(addr, p as u32);
            }
            let kind = alu_kind((op >> 3) & 7);
            let form = op & 7;
            match form {
                0 | 1 => {
                    let sz = if form == 0 { 1 } else { s };
                    let (m, rg, rm) = match read_mrm(bytes, p) {
                        Some(v) => v,
                        None => return bad(addr, p as u32),
                    };
                    let src = Operand::Reg(if sz == 1 {
                        reg_byte(rg, rex.present, rex.r)
                    } else {
                        reg_full(rg, rex.r, sz)
                    });
                    let dst = if m == 3 {
                        p += 1;
                        Operand::Reg(if sz == 1 {
                            reg_byte(rm, rex.present, rex.b)
                        } else {
                            reg_full(rm, rex.b, sz)
                        })
                    } else {
                        match mem_operand(bytes, &mut p, m, rm, &rex, sz) {
                            Some(mem) => Operand::Mem(mem),
                            None => return bad(addr, p as u32),
                        }
                    };
                    Some((kind, vec![dst, src]))
                }
                2 | 3 => {
                    let sz = if form == 2 { 1 } else { s };
                    let (m, rg, rm) = match read_mrm(bytes, p) {
                        Some(v) => v,
                        None => return bad(addr, p as u32),
                    };
                    let dst = Operand::Reg(reg_full(rg, rex.r, sz));
                    let src = if m == 3 {
                        p += 1;
                        Operand::Reg(if sz == 1 {
                            reg_byte(rm, rex.present, rex.b)
                        } else {
                            reg_full(rm, rex.b, sz)
                        })
                    } else {
                        match mem_operand(bytes, &mut p, m, rm, &rex, sz) {
                            Some(mem) => Operand::Mem(mem),
                            None => return bad(addr, p as u32),
                        }
                    };
                    Some((kind, vec![dst, src]))
                }
                4 => {
                    let imm = match rd_u8(bytes, p) {
                        Some(v) => v as i64,
                        None => return bad(addr, p as u32),
                    };
                    p += 1;
                    Some((kind, vec![Operand::Reg(Reg::new(0, 1)), Operand::Imm(imm)]))
                }
                _ => {
                    let imm = match rd_i32(bytes, p) {
                        Some(v) => v,
                        None => return bad(addr, p as u32),
                    };
                    p += 4;
                    Some((kind, vec![Operand::Reg(Reg::new(0, s)), Operand::Imm(imm)]))
                }
            }
        }
        _ => return bad(addr, p as u32),
    };
    match kind_ops {
        Some((kind, ops)) => Insn {
            addr,
            len: p as u32,
            kind,
            ops,
            rep,
            repne,
        },
        None => bad(addr, p as u32),
    }
}

fn read_mrm(b: &[u8], p: usize) -> Option<(u8, u8, u8)> {
    let v = rd_u8(b, p)?;
    Some((v >> 6, (v >> 3) & 7, v & 7))
}

fn xmm_reg(bits: u8, ext: bool) -> Reg {
    Reg::new(XMM_BASE + (bits | if ext { 8 } else { 0 }), 16)
}

fn decode_vex(bytes: &[u8], addr: u64, mut p: usize, op: u8) -> Insn {
    let vex_bad = |len: u32| Insn {
        addr,
        len,
        kind: InsnKind::Bad,
        ops: Vec::new(),
        rep: false,
        repne: false,
    };
    let (r, x, b, vvvv, vlen, pp, mmm) = if op == 0xC5 {
        let v = match rd_u8(bytes, p) {
            Some(v) => v,
            None => return vex_bad(p as u32),
        };
        p += 1;
        (
            (v & 0x80) == 0,
            false,
            false,
            (v >> 3) & 0xF,
            v & 0x04 != 0,
            v & 0x03,
            1u8,
        )
    } else {
        let b1 = match rd_u8(bytes, p) {
            Some(v) => v,
            None => return vex_bad(p as u32),
        };
        let b2 = match rd_u8(bytes, p + 1) {
            Some(v) => v,
            None => return vex_bad((p + 1) as u32),
        };
        p += 2;
        (
            (b1 & 0x80) == 0,
            (b1 & 0x40) == 0,
            (b1 & 0x20) == 0,
            (b2 >> 3) & 0xF,
            b2 & 0x04 != 0,
            b2 & 0x03,
            b1 & 0x1F,
        )
    };
    let op2 = match rd_u8(bytes, p) {
        Some(v) => v,
        None => return vex_bad(p as u32),
    };
    p += 1;
    let vsz = if vlen { 32u8 } else { 16u8 };
    let xr = |bits: u8, ext: bool| Reg::new(XMM_BASE + (bits | if ext { 8 } else { 0 }), vsz);
    let (m, rg, rm) = match read_mrm(bytes, p) {
        Some(v) => v,
        None => return vex_bad(p as u32),
    };
    let vex_rex = Rex {
        w: false,
        r,
        x,
        b,
        present: true,
    };
    let mem = |msize: u8, p: &mut usize| -> Option<Operand> {
        if m == 3 {
            *p += 1;
            return Some(Operand::Reg(xr(rm, b)));
        }
        mem_operand(bytes, p, m, rm, &vex_rex, msize).map(Operand::Mem)
    };
    let done = |kind, ops: Vec<Operand>, len: u32| Insn {
        addr,
        len,
        kind,
        ops,
        rep: false,
        repne: false,
    };
    let dst = Operand::Reg(xr(rg, r));
    let vreg = Reg::new(
        XMM_BASE
            + (if vvvv == 0xF {
                rg | if r { 8 } else { 0 }
            } else {
                0xF ^ vvvv
            }),
        vsz,
    );
    if mmm != 1 {
        let stem = match op2 {
            0x98 | 0xA8 | 0xB8 | 0x99 | 0xA9 | 0xB9 => "vfmadd",
            0x9C | 0xAC | 0xBC | 0x9D | 0xAD | 0xBD => "vfnmadd",
            0x9E | 0xAE | 0xBE | 0x9F | 0xAF | 0xBF => "vfmsub",
            0x96 | 0xA6 | 0xB6 => "vfmaddsub",
            0x97 | 0xA7 | 0xB7 => "vfmsubadd",
            _ => "",
        };
        let (mnem, msize) = if stem.is_empty() {
            (
                format!("vop{}{:02x}", if mmm == 2 { "38" } else { "3a" }, op2),
                vsz,
            )
        } else {
            let round = match op2 & 0xF0 {
                0x90 => "132",
                0xA0 => "213",
                _ => "231",
            };
            let sfx = match pp {
                2 => "ss",
                3 => "sd",
                1 => "pd",
                _ => "ps",
            };
            let ms = match pp {
                2 => 4,
                3 => 8,
                _ => vsz,
            };
            (format!("{stem}{round}{sfx}"), ms)
        };
        match mem(msize, &mut p) {
            Some(s2) => {
                return done(
                    InsnKind::Sse(mnem),
                    vec![dst, Operand::Reg(vreg), s2],
                    p as u32,
                )
            }
            None => return vex_bad(p as u32),
        }
    }
    match op2 {
        0x10 | 0x28 => {
            let (kind, msize) = match (op2, pp) {
                (0x28, 1) => (InsnKind::VMovapd, vsz),
                (0x28, _) => (InsnKind::VMovaps, vsz),
                (_, 2) => (InsnKind::VMovss, 4),
                (_, 3) => (InsnKind::VMovsd, 8),
                (_, 1) => (InsnKind::VMovupd, vsz),
                _ => (InsnKind::VMovups, vsz),
            };
            match mem(msize, &mut p) {
                Some(src) => done(kind, vec![dst, src], p as u32),
                None => vex_bad(p as u32),
            }
        }
        0x11 | 0x29 => {
            let (kind, msize) = match (op2, pp) {
                (0x29, 1) => (InsnKind::VMovapd, vsz),
                (0x29, _) => (InsnKind::VMovaps, vsz),
                (_, 2) => (InsnKind::VMovss, 4),
                (_, 3) => (InsnKind::VMovsd, 8),
                (_, 1) => (InsnKind::VMovupd, vsz),
                _ => (InsnKind::VMovups, vsz),
            };
            match mem(msize, &mut p) {
                Some(d) => done(kind, vec![d, Operand::Reg(xr(rg, r))], p as u32),
                None => vex_bad(p as u32),
            }
        }
        0x57 | 0xEF => {
            let kind = match (op2, pp) {
                (0x57, 0) => InsnKind::Xorps,
                (0x57, _) => InsnKind::Vxorps,
                (_, 0) => InsnKind::Pxor,
                _ => InsnKind::Vpxor,
            };
            match mem(vsz, &mut p) {
                Some(s2) => done(kind, vec![dst, Operand::Reg(vreg), s2], p as u32),
                None => vex_bad(p as u32),
            }
        }
        0x58 | 0x59 | 0x5C | 0x5E => {
            let stem = match op2 {
                0x58 => "add",
                0x59 => "mul",
                0x5C => "sub",
                _ => "div",
            };
            let (sfx, msize) = match pp {
                2 => ("ss", 4),
                3 => ("sd", 8),
                1 => ("pd", vsz),
                _ => ("ps", vsz),
            };
            match mem(msize, &mut p) {
                Some(s2) => done(
                    InsnKind::Sse(format!("v{stem}{sfx}")),
                    vec![dst, Operand::Reg(vreg), s2],
                    p as u32,
                ),
                None => vex_bad(p as u32),
            }
        }
        0x2E | 0x2F => {
            let stem = if op2 == 0x2E { "ucomis" } else { "comis" };
            let (sfx, msize) = if pp == 1 { ("d", 8) } else { ("s", 4) };
            match mem(msize, &mut p) {
                Some(s2) => done(
                    InsnKind::Sse(format!("v{stem}{sfx}")),
                    vec![dst, s2],
                    p as u32,
                ),
                None => vex_bad(p as u32),
            }
        }
        _ => vex_bad(p as u32),
    }
}

fn wide(o: Operand) -> Operand {
    match o {
        Operand::Reg(r) => Operand::Reg(Reg::new(r.slot, 8)),
        Operand::Mem(mut m) => {
            m.size = 8;
            Operand::Mem(m)
        }
        other => other,
    }
}

#[cfg(test)]
mod tests {
    use super::decode;
    use crate::core::*;

    fn dis(code: &[u8]) -> String {
        decode(code, 0x1000).to_string()
    }

    fn kind_of(code: &[u8]) -> InsnKind {
        decode(code, 0x1000).kind
    }

    #[test]
    fn basic_moves() {
        assert_eq!(dis(&[0x48, 0x89, 0xe5]), "mov rbp, rsp");
        assert_eq!(dis(&[0x89, 0xc8]), "mov eax, ecx");
        assert_eq!(dis(&[0x88, 0xc8]), "mov al, cl");
        assert_eq!(
            dis(&[0x48, 0x8b, 0x45, 0xf8]),
            "mov rax, qword ptr [rbp - 0x8]"
        );
        assert_eq!(dis(&[0xb8, 0x05, 0x00, 0x00, 0x00]), "mov eax, 0x5");
        assert_eq!(
            dis(&[0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00]),
            "mov rax, 0x100000000"
        );
        assert_eq!(dis(&[0xb0, 0x7f]), "mov al, 0x7f");
        assert_eq!(dis(&[0x40, 0xb4, 0x7f]), "mov spl, 0x7f");
        assert_eq!(dis(&[0x88, 0x45, 0xf5]), "mov byte ptr [rbp - 0xb], al");
    }

    #[test]
    fn alu_ops() {
        assert_eq!(dis(&[0x31, 0xc8]), "xor eax, ecx");
        assert_eq!(dis(&[0x48, 0x31, 0xc8]), "xor rax, rcx");
        assert_eq!(dis(&[0x29, 0xc8]), "sub eax, ecx");
        assert_eq!(dis(&[0x48, 0x83, 0xc0, 0x08]), "add rax, 0x8");
        assert_eq!(dis(&[0x83, 0xc0, 0xfe]), "add eax, -0x2");
        assert_eq!(
            dis(&[0x81, 0xe0, 0xff, 0xff, 0x00, 0x00]),
            "and eax, 0xffff"
        );
        assert_eq!(dis(&[0x39, 0xc8]), "cmp eax, ecx");
        assert_eq!(dis(&[0x48, 0x39, 0xc8]), "cmp rax, rcx");
        assert_eq!(dis(&[0x85, 0xc8]), "test eax, ecx");
        assert_eq!(dis(&[0x3c, 0x41]), "cmp al, 0x41");
    }

    #[test]
    fn branches() {
        assert_eq!(kind_of(&[0xeb, 0x05]), InsnKind::Jmp);
        let i = decode(&[0xeb, 0x05], 0x1000);
        assert_eq!(i.direct_target(), Some(0x1007));
        let i = decode(&[0xe9, 0x00, 0x00, 0x00, 0x00], 0x1000);
        assert_eq!(i.direct_target(), Some(0x1005));
        let i = decode(&[0x74, 0x02], 0x1000);
        assert_eq!(i.kind, InsnKind::Jcc(Cond::E));
        assert_eq!(i.direct_target(), Some(0x1004));
        let i = decode(&[0x0f, 0x84, 0x10, 0x00, 0x00, 0x00], 0x1000);
        assert_eq!(i.kind, InsnKind::Jcc(Cond::E));
        assert_eq!(i.direct_target(), Some(0x1016));
        let i = decode(&[0xe8, 0x00, 0x00, 0x00, 0x00], 0x1000);
        assert_eq!(i.kind, InsnKind::Call);
        assert_eq!(i.direct_target(), Some(0x1005));
        let i = decode(&[0xe2, 0xfd], 0x1000);
        assert_eq!(i.kind, InsnKind::Loop);
        assert_eq!(i.direct_target(), Some(0xfff));
        assert_eq!(dis(&[0xc3]), "ret");
        assert_eq!(dis(&[0x41, 0x50]), "push r8");
        assert_eq!(dis(&[0x58]), "pop rax");
    }

    #[test]
    fn rip_relative() {
        let i = decode(&[0x48, 0x8b, 0x05, 0x11, 0x00, 0x00, 0x00], 0x1000);
        match &i.ops[1] {
            Operand::Mem(m) => {
                assert_eq!(m.base, Some(Reg::rip()));
                assert_eq!(m.disp, 0x11);
                assert_eq!(m.size, 8);
            }
            _ => panic!("expected mem"),
        }
        assert_eq!(
            dis(&[0x8b, 0x05, 0x11, 0x00, 0x00, 0x00]),
            "mov eax, dword ptr [rip + 0x11]"
        );
    }

    #[test]
    fn sib_and_rex() {
        assert_eq!(
            dis(&[0x48, 0x8b, 0x04, 0xc5, 0x10, 0x00, 0x00, 0x00]),
            "mov rax, qword ptr [rax*8 + 0x10]"
        );
        assert_eq!(
            dis(&[0x48, 0x8b, 0x44, 0xc8, 0x10]),
            "mov rax, qword ptr [rax + rcx*8 + 0x10]"
        );
        assert_eq!(
            dis(&[0x8b, 0x44, 0x24, 0x08]),
            "mov eax, dword ptr [rsp + 0x8]"
        );
        assert_eq!(dis(&[0x44, 0x89, 0xc1]), "mov ecx, r8d");
        assert_eq!(dis(&[0x44, 0x88, 0xc1]), "mov cl, r8b");
        assert_eq!(dis(&[0x40, 0x88, 0xf0]), "mov al, sil");
        assert_eq!(dis(&[0x88, 0xf0]), "mov al, dh");
    }

    #[test]
    fn special_insns() {
        assert_eq!(dis(&[0xf3, 0x0f, 0x1e, 0xfa]), "endbr64");
        assert_eq!(dis(&[0x0f, 0x1f, 0x44, 0x00, 0x00]), "nop");
        assert_eq!(dis(&[0x90]), "nop");
        assert_eq!(dis(&[0x48, 0x98]), "cdqe");
        assert_eq!(dis(&[0x98]), "cwde");
        assert_eq!(dis(&[0x48, 0x99]), "cqo");
        assert_eq!(dis(&[0x0f, 0x05]), "syscall");
        assert_eq!(dis(&[0x0f, 0xa2]), "cpuid");
        assert_eq!(dis(&[0x0f, 0x94, 0xc0]), "sete al");
        assert_eq!(dis(&[0x0f, 0x44, 0xc1]), "cmove eax, ecx");
        assert_eq!(dis(&[0x0f, 0xaf, 0xc1]), "imul eax, ecx");
        assert_eq!(
            dis(&[0x69, 0xc1, 0x05, 0x00, 0x00, 0x00]),
            "imul eax, ecx, 0x5"
        );
        assert_eq!(dis(&[0x6b, 0xc1, 0x05]), "imul eax, ecx, 0x5");
        assert_eq!(dis(&[0xc1, 0xe0, 0x04]), "shl eax, 0x4");
        assert_eq!(dis(&[0xd3, 0xe0]), "shl eax, cl");
        assert_eq!(dis(&[0x0f, 0xc8]), "bswap eax");
        assert_eq!(
            dis(&[0xf7, 0x35, 0x00, 0x00, 0x00, 0x00]),
            "div dword ptr [rip + 0x0]"
        );
        assert_eq!(dis(&[0xf7, 0xd8]), "neg eax");
        assert_eq!(dis(&[0xf7, 0xd0]), "not eax");
        assert_eq!(dis(&[0xff, 0xd0]), "call rax");
        assert_eq!(
            dis(&[0xff, 0x25, 0x00, 0x00, 0x00, 0x00]),
            "jmp qword ptr [rip + 0x0]"
        );
        assert_eq!(dis(&[0xc9]), "leave");
        assert_eq!(dis(&[0x63, 0xc1]), "movsxd eax, ecx");
        assert_eq!(dis(&[0x0f, 0xb6, 0xc1]), "movzx eax, cl");
        assert_eq!(dis(&[0x0f, 0xbf, 0xc1]), "movsx eax, cx");
        assert_eq!(dis(&[0x0f, 0xa3, 0xc1]), "bt ecx, eax");
        assert_eq!(dis(&[0x0f, 0xba, 0xe1, 0x03]), "bt ecx, 0x3");
        assert_eq!(dis(&[0x0f, 0xc1, 0xc1]), "xadd ecx, eax");
        assert_eq!(dis(&[0x87, 0xc1]), "xchg ecx, eax");
        assert_eq!(dis(&[0x91]), "xchg rax, rcx");
        assert_eq!(dis(&[0x6a, 0xff]), "push -0x1");
        assert_eq!(dis(&[0x68, 0x00, 0x00, 0x00, 0x40]), "push 0x40000000");
        assert_eq!(dis(&[0xf3, 0xaa]), "rep stos byte ptr 0x1");
    }

    #[test]
    fn bad_and_progress() {
        let i = decode(&[0x0f, 0x57], 0x1000);
        assert_eq!(i.kind, InsnKind::Bad);
        assert_eq!(i.len, 2);
        let i = decode(&[0xc4], 0x1000);
        assert_eq!(i.kind, InsnKind::Bad);
        assert_eq!(i.len, 1);
        let i = decode(&[], 0x1000);
        assert_eq!(i.kind, InsnKind::Bad);
        assert!(i.len >= 1);
        let i = decode(&[0x48], 0x1000);
        assert_eq!(i.kind, InsnKind::Bad);
    }

    #[test]
    fn length_consistency() {
        let samples: Vec<&[u8]> = vec![
            &[0x48, 0x89, 0xe5],
            &[0xf3, 0x0f, 0x1e, 0xfa],
            &[0x48, 0x8d, 0x3d, 0x00, 0x00, 0x00, 0x00],
            &[0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00],
            &[0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00],
            &[0x48, 0xb8, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f],
        ];
        for c in samples {
            let i = decode(c, 0);
            assert_eq!(i.len as usize, c.len(), "len mismatch for {c:02x?}");
        }
    }

    #[test]
    fn sse_copies() {
        assert_eq!(dis(&[0xf3, 0x0f, 0x10, 0xc1]), "movss xmm0, xmm1");
        assert_eq!(
            dis(&[0xf3, 0x0f, 0x11, 0x45, 0xf8]),
            "movss dword ptr [rbp - 0x8], xmm0"
        );
        assert_eq!(
            dis(&[0xf3, 0x0f, 0x10, 0x45, 0xf8]),
            "movss xmm0, dword ptr [rbp - 0x8]"
        );
        assert_eq!(
            dis(&[0xf2, 0x0f, 0x10, 0x45, 0xf8]),
            "movsd xmm0, qword ptr [rbp - 0x8]"
        );
        assert_eq!(
            dis(&[0xf2, 0x0f, 0x11, 0x45, 0xf8]),
            "movsd qword ptr [rbp - 0x8], xmm0"
        );
        assert_eq!(
            dis(&[0x0f, 0x28, 0x45, 0xf8]),
            "movaps xmm0, xmmword ptr [rbp - 0x8]"
        );
        assert_eq!(
            dis(&[0x0f, 0x29, 0x45, 0xf8]),
            "movaps xmmword ptr [rbp - 0x8], xmm0"
        );
        assert_eq!(
            dis(&[0x66, 0x0f, 0x28, 0x45, 0xf8]),
            "movapd xmm0, xmmword ptr [rbp - 0x8]"
        );
        assert_eq!(
            dis(&[0x0f, 0x10, 0x45, 0xf8]),
            "movups xmm0, xmmword ptr [rbp - 0x8]"
        );
        assert_eq!(
            dis(&[0x66, 0x0f, 0x11, 0x45, 0xf8]),
            "movupd xmmword ptr [rbp - 0x8], xmm0"
        );
        assert_eq!(dis(&[0xf3, 0x44, 0x0f, 0x10, 0xc1]), "movss xmm8, xmm1");
        assert_eq!(dis(&[0x0f, 0x28, 0xd1]), "movaps xmm2, xmm1");
        let i = decode(&[0xf3, 0x0f, 0x10, 0xc1], 0);
        assert!(!i.rep && !i.repne);
    }

    #[test]
    fn vex_avx() {
        assert_eq!(dis(&[0xc5, 0xf9, 0xef, 0xc0]), "vpxor xmm0, xmm0, xmm0");
        assert_eq!(dis(&[0xc5, 0xfd, 0xef, 0xc0]), "vpxor ymm0, ymm0, ymm0");
        assert_eq!(dis(&[0xc5, 0xf8, 0x28, 0xc1]), "vmovaps xmm0, xmm1");
        assert_eq!(dis(&[0xc5, 0xf3, 0x58, 0xd0]), "vaddsd xmm2, xmm1, xmm0");
        assert_eq!(
            dis(&[0xc5, 0xfb, 0x11, 0x45, 0xf8]),
            "vmovsd qword ptr [rbp - 0x8], xmm0"
        );
        assert_eq!(
            dis(&[0xc5, 0xfa, 0x10, 0x45, 0xf8]),
            "vmovss xmm0, dword ptr [rbp - 0x8]"
        );
        assert_eq!(dis(&[0xc5, 0xf9, 0x2e, 0xc1]), "vucomisd xmm0, xmm1");
        assert_eq!(
            dis(&[0xc4, 0xe1, 0x71, 0xef, 0xc1]),
            "vpxor xmm0, xmm1, xmm1"
        );
        assert_eq!(
            dis(&[0xc4, 0xe2, 0xf1, 0x99, 0xc0]),
            "vfmadd132pd xmm0, xmm1, xmm0"
        );
        assert_eq!(
            dis(&[0xc4, 0xe3, 0x79, 0x57, 0xc1]),
            "vop3a57 xmm0, xmm0, xmm1"
        );
    }
}
