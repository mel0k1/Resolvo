use crate::arch::decode;
use crate::core::{Insn, InsnKind, MemOperand, Operand};
use crate::loader::Binary;
use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};

const MAX_BLOCKS_PER_FUNC: usize = 8192;
const MAX_TABLE_ENTRIES: usize = 1024;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum EdgeKind {
    Fall,
    Branch,
    Jump,
}

#[derive(Clone, Debug, Default)]
pub struct Block {
    pub addr: u64,
    pub insns: Vec<Insn>,
    pub succs: Vec<(EdgeKind, u64)>,
    pub switch_targets: Vec<u64>,
    pub table_base: u64,
    pub switch_snap: Option<(u8, Option<u64>)>,
}

impl Block {
    pub fn last_insn(&self) -> Option<&Insn> {
        self.insns.last()
    }

    pub fn end_addr(&self) -> u64 {
        self.insns.last().map(|i| i.end()).unwrap_or(self.addr)
    }
}

#[derive(Clone, Debug)]
pub struct Function {
    pub addr: u64,
    pub name: Option<String>,
    pub blocks: BTreeMap<u64, Block>,
    pub has_indirect: bool,
    pub syscall_terminal: bool,
}

impl Function {
    pub fn block_list(&self) -> Vec<&Block> {
        self.blocks.values().collect()
    }

    pub fn callee_targets(&self) -> Vec<u64> {
        let mut out = Vec::new();
        for b in self.blocks.values() {
            for i in &b.insns {
                if i.kind == InsnKind::Call {
                    if let Some(Operand::Imm(t)) = i.ops.first() {
                        out.push(*t as u64);
                    }
                }
            }
        }
        out
    }
}

#[derive(Clone, Debug, Default)]
pub struct Program {
    pub funcs: Vec<Function>,
    pub syscall_terminal: bool,
}

impl Program {
    pub fn func_at(&self, addr: u64) -> Option<&Function> {
        self.funcs.iter().find(|f| f.addr == addr)
    }

    pub fn func_addrs(&self) -> HashSet<u64> {
        self.funcs.iter().map(|f| f.addr).collect()
    }
}

fn bytes_at(bin: &Binary, va: u64) -> Option<Vec<u8>> {
    let s = bin.section_at(va)?;
    let off = (va - s.va) as usize;
    if off >= s.vsize as usize {
        return None;
    }
    let n = (s.vsize as usize - off).min(15);
    let mut v = vec![0u8; n];
    let avail = s.bytes.len().saturating_sub(off).min(n);
    v[..avail].copy_from_slice(&s.bytes[off..off + avail]);
    Some(v)
}

fn decode_at(bin: &Binary, cache: &mut BTreeMap<u64, Insn>, addr: u64) -> Insn {
    if let Some(i) = cache.get(&addr) {
        return i.clone();
    }
    let insn = match bytes_at(bin, addr) {
        Some(b) => decode(&b, addr),
        None => Insn {
            addr,
            len: 1,
            kind: InsnKind::Bad,
            ops: Vec::new(),
            rep: false,
            repne: false,
        },
    };
    cache.insert(addr, insn.clone());
    insn
}

fn last_write_before(insns: &[Insn], slot: u8, k: usize) -> Option<u64> {
    for i in insns[..k.min(insns.len())].iter().rev() {
        if matches!(
            i.kind,
            InsnKind::Jmp
                | InsnKind::Jcc(_)
                | InsnKind::Cmp
                | InsnKind::Test
                | InsnKind::Call
                | InsnKind::Push
                | InsnKind::Ret
                | InsnKind::RetImm
        ) {
            continue;
        }
        if let Some(Operand::Reg(r)) = i.ops.first() {
            if r.slot == slot {
                return Some(i.addr);
            }
        }
    }
    None
}

fn detect_jump_table(
    bin: &Binary,
    mem: &MemOperand,
    next_addr: u64,
) -> Option<(u64, Vec<u64>, Option<u8>)> {
    let index = mem.index?;
    if mem.scale != 8 || index.size != 8 {
        return None;
    }
    let table = match mem.base {
        None => {
            if mem.disp <= 0 {
                return None;
            }
            mem.disp as u64
        }
        Some(b) if b.slot == crate::core::RIP_SLOT => {
            (next_addr as i64).wrapping_add(mem.disp) as u64
        }
        _ => return None,
    };
    let mut targets = Vec::new();
    for i in 0..MAX_TABLE_ENTRIES {
        let Some(t) = bin.read_u64(table + (i as u64) * 8) else {
            break;
        };
        if !bin.is_exec(t) {
            break;
        }
        targets.push(t);
    }
    if targets.len() >= 2 && targets.len() < MAX_TABLE_ENTRIES {
        Some((table, targets, Some(index.slot)))
    } else {
        None
    }
}

#[derive(Clone, Debug)]
enum TabVal {
    Scaled(u64),
    Lea(u64),
    Load32(Box<TabVal>, Box<TabVal>, u64),
    Sext(Box<TabVal>),
    Sum(Box<TabVal>, Box<TabVal>),
    Unknown,
}

fn tab_val(map: &HashMap<u8, TabVal>, r: &crate::core::Reg) -> TabVal {
    map.get(&r.slot).cloned().unwrap_or(TabVal::Unknown)
}

fn tab_load_parts(v: &TabVal) -> Option<(&TabVal, &TabVal, u64)> {
    match v {
        TabVal::Load32(a, b, s) => Some((a, b, *s)),
        _ => None,
    }
}

fn tab_ot_elem(a: &TabVal, b: &TabVal, scale: u64) -> Option<(u64, u64)> {
    match (a, b) {
        (TabVal::Lea(ot), TabVal::Scaled(sc)) => Some((*ot, *sc)),
        (TabVal::Scaled(sc), TabVal::Lea(ot)) => Some((*ot, *sc)),
        (TabVal::Lea(ot), _) => Some((*ot, scale)),
        (_, TabVal::Lea(ot)) => Some((*ot, scale)),
        _ => None,
    }
}

fn tab_resolve_indexed(v: &TabVal) -> Option<(u64, u64)> {
    match v {
        TabVal::Sext(inner) => {
            let (a, b, s) = tab_load_parts(inner)?;
            let (ot, mut elem) = tab_ot_elem(a, b, s)?;
            if elem == 1 {
                return None;
            }
            if elem != 4 {
                elem = 4;
            }
            Some((ot, elem))
        }
        _ => None,
    }
}

fn tab_targets(
    bin: &Binary,
    ot: u64,
    elem: u64,
    base: u64,
    snap: Option<(u8, Option<u64>)>,
) -> Option<(u64, Vec<u64>, Option<(u8, Option<u64>)>)> {
    let mut targets = Vec::new();
    for i in 0..MAX_TABLE_ENTRIES {
        let Some(raw) = bin.read_u64(ot + (i as u64) * elem) else {
            break;
        };
        let off = raw as u32 as i32;
        let t = (base as i64).wrapping_add(off as i64) as u64;
        if !bin.is_exec(t) {
            break;
        }
        targets.push(t);
    }
    if targets.len() >= 2 && targets.len() < MAX_TABLE_ENTRIES {
        Some((ot, targets, snap))
    } else {
        None
    }
}

fn detect_two_level_table(
    bin: &Binary,
    insns: &[Insn],
    jump: &Operand,
) -> Option<(u64, Vec<u64>, Option<(u8, Option<u64>)>)> {
    let mut map: HashMap<u8, TabVal> = HashMap::new();
    let mut idx_slot: Option<u8> = None;
    let mut idx_pos: usize = 0;
    for i in insns {
        let next = i.addr + i.len as u64;
        if i.kind == InsnKind::Cdqe {
            if let Some(x) = map.get(&0).cloned() {
                map.insert(0, TabVal::Sext(Box::new(x)));
            }
            continue;
        }
        let pair: Option<(&crate::core::Reg, &Operand)> = match (i.ops.first(), i.ops.get(1)) {
            (Some(Operand::Reg(d)), Some(o)) => Some((d, o)),
            _ => None,
        };
        let Some((d, src)) = pair else {
            continue;
        };
        let v = match (&i.kind, src) {
            (InsnKind::Lea, Operand::Mem(m)) => match (m.base, m.index) {
                (None, Some(_)) if m.disp == 0 => {
                    idx_slot = m.index.map(|r| r.slot);
                    idx_pos = insns.iter().position(|x| x.addr == i.addr).unwrap_or(0);
                    TabVal::Scaled(m.scale as u64)
                }
                (Some(b), None) if b.slot == crate::core::RIP_SLOT => {
                    TabVal::Lea((next as i64 + m.disp) as u64)
                }
                _ => TabVal::Unknown,
            },
            (InsnKind::Mov, Operand::Mem(m)) => match (m.base, m.index) {
                (Some(b), Some(ix)) if b.slot != crate::core::RIP_SLOT => {
                    if m.scale > 1 {
                        idx_slot = Some(ix.slot);
                        idx_pos = insns.iter().position(|x| x.addr == i.addr).unwrap_or(0);
                    }
                    TabVal::Load32(
                        Box::new(tab_val(&map, &b)),
                        Box::new(tab_val(&map, &ix)),
                        m.scale as u64,
                    )
                }
                _ => TabVal::Unknown,
            },
            (InsnKind::Mov | InsnKind::Movzx, Operand::Reg(s)) => tab_val(&map, s),
            (InsnKind::Movsx | InsnKind::Movsxd, Operand::Reg(s)) => {
                TabVal::Sext(Box::new(tab_val(&map, s)))
            }
            (InsnKind::Cdqe, Operand::Reg(s)) => TabVal::Sext(Box::new(tab_val(&map, s))),
            (InsnKind::Add, Operand::Reg(s)) => {
                let a = tab_val(&map, d);
                let b = tab_val(&map, s);
                TabVal::Sum(Box::new(a), Box::new(b))
            }
            _ => TabVal::Unknown,
        };
        if !matches!(v, TabVal::Unknown) {
            map.insert(d.slot, v);
        } else {
            map.remove(&d.slot);
        }
    }
    let (v, base) = match jump {
        Operand::Reg(r) => (map.get(&r.slot)?.clone(), None),
        Operand::Mem(m) => {
            if m.index.is_some() {
                return None;
            }
            let b = m.base.as_ref()?;
            (map.get(&b.slot)?.clone(), Some(m.disp as u64))
        }
        _ => return None,
    };
    match (&v, base) {
        (TabVal::Sum(x, y), None) => {
            let base = match (&**x, &**y) {
                (TabVal::Lea(b), other) if matches!(tab_resolve_indexed(other), Some(_)) => *b,
                (other, TabVal::Lea(b)) if matches!(tab_resolve_indexed(other), Some(_)) => *b,
                _ => return None,
            };
            let indexed = if tab_resolve_indexed(x).is_some() {
                x
            } else {
                y
            };
            let snap = idx_slot.map(|s| (s, last_write_before(insns, s, idx_pos)));
            let (ot, elem) = tab_resolve_indexed(indexed)?;
            tab_targets(bin, ot, elem, base, snap)
        }
        (other, Some(b)) => {
            let snap = idx_slot.map(|s| (s, last_write_before(insns, s, idx_pos)));
            let (ot, elem) = tab_resolve_indexed(other)?;
            tab_targets(bin, ot, elem, b, snap)
        }
        _ => None,
    }
}

fn resolve_got(bin: &Binary, m: &MemOperand, next: u64) -> Option<u64> {
    if m.base
        .map(|b| b.slot == crate::core::RIP_SLOT)
        .unwrap_or(false)
        && m.index.is_none()
    {
        let va = (next as i64).wrapping_add(m.disp) as u64;
        if bin.symbol_at(va).is_some() {
            return Some(va);
        }
        let t = bin.read_u64(va)?;
        if bin.is_exec(t) {
            return Some(t);
        }
    }
    None
}

fn is_conditional(kind: &InsnKind) -> bool {
    matches!(
        kind,
        InsnKind::Jcc(_) | InsnKind::Loop | InsnKind::Loope | InsnKind::Loopne | InsnKind::Jrcxz
    )
}

fn stops_flow(kind: &InsnKind) -> bool {
    matches!(
        kind,
        InsnKind::Ret | InsnKind::RetImm | InsnKind::Ud2 | InsnKind::Int3 | InsnKind::Bad
    )
}

fn explore_function(
    bin: &Binary,
    cache: &mut BTreeMap<u64, Insn>,
    start: u64,
    name: Option<String>,
    sys_term: bool,
) -> Function {
    let mut blocks: BTreeMap<u64, Block> = BTreeMap::new();
    let mut leaders: Vec<u64> = vec![start];
    let mut seen: HashSet<u64> = HashSet::new();
    let mut queued: HashSet<u64> = HashSet::from([start]);
    let mut has_indirect = false;
    while let Some(addr) = leaders.pop() {
        let split_needed = blocks
            .range(..addr)
            .next_back()
            .map(|(&baddr, b)| baddr < addr && b.end_addr() > addr)
            .unwrap_or(false);
        if split_needed {
            let (&baddr, _) = blocks.range(..addr).next_back().unwrap();
            let (tail, orig_succs, orig_switch, orig_idx) = {
                let b = blocks.get_mut(&baddr).unwrap();
                let idx = b
                    .insns
                    .iter()
                    .position(|i| i.addr == addr)
                    .unwrap_or(usize::MAX);
                if idx == usize::MAX {
                    (Vec::new(), Vec::new(), Vec::new(), None)
                } else {
                    let tail = b.insns.split_off(idx);
                    let orig_succs = std::mem::take(&mut b.succs);
                    let orig_switch = std::mem::take(&mut b.switch_targets);
                    let orig_idx = std::mem::take(&mut b.switch_snap);
                    (tail, orig_succs, orig_switch, orig_idx)
                }
            };
            if !tail.is_empty() {
                blocks.insert(
                    addr,
                    Block {
                        addr,
                        insns: tail,
                        succs: orig_succs,
                        switch_targets: orig_switch,
                        table_base: 0,
                        switch_snap: orig_idx,
                    },
                );
                let b = blocks.get_mut(&baddr).unwrap();
                b.succs = vec![(EdgeKind::Fall, addr)];
            }
        }
        if seen.contains(&addr) || blocks.contains_key(&addr) {
            continue;
        }
        seen.insert(addr);
        if blocks.len() >= MAX_BLOCKS_PER_FUNC {
            has_indirect = true;
            break;
        }
        let mut block = Block {
            addr,
            insns: Vec::new(),
            succs: Vec::new(),
            switch_targets: Vec::new(),
            table_base: 0,
            switch_snap: None,
        };
        let mut p = addr;
        loop {
            if p != addr && (blocks.contains_key(&p) || seen.contains(&p) || queued.contains(&p)) {
                block.succs.push((EdgeKind::Fall, p));
                break;
            }
            if blocks.contains_key(&p) {
                block.succs.push((EdgeKind::Fall, p));
                break;
            }
            let insn = decode_at(bin, cache, p);
            let next = insn.end();
            block.insns.push(insn.clone());
            match &insn.kind {
                InsnKind::Jmp => {
                    if let Some(Operand::Imm(t)) = insn.ops.first() {
                        queued.insert(*t as u64);
                        leaders.push(*t as u64);
                        block.succs.push((EdgeKind::Jump, *t as u64));
                    } else {
                        let detected = match insn.ops.first() {
                            Some(Operand::Mem(m)) => detect_jump_table(bin, m, next)
                                .map(|(t, ts, slot)| {
                                    let k = block.insns.len().saturating_sub(1);
                                    (
                                        t,
                                        ts,
                                        slot.map(|s| (s, last_write_before(&block.insns, s, k))),
                                    )
                                })
                                .or_else(|| {
                                    detect_two_level_table(
                                        bin,
                                        &block.insns,
                                        insn.ops.first().unwrap(),
                                    )
                                }),
                            Some(Operand::Reg(_)) => {
                                detect_two_level_table(bin, &block.insns, insn.ops.first().unwrap())
                            }
                            _ => None,
                        };
                        match detected {
                            Some((table, targets, idx)) => {
                                block.switch_targets = targets.clone();
                                block.table_base = table;
                                block.switch_snap = idx;
                                for t in targets {
                                    queued.insert(t);
                                    leaders.push(t);
                                }
                            }
                            None => {
                                has_indirect = true;
                            }
                        }
                    }
                    break;
                }
                k if is_conditional(k) => {
                    if let Some(Operand::Imm(t)) = insn.ops.first() {
                        queued.insert(*t as u64);
                        queued.insert(*t as u64);
                        leaders.push(*t as u64);
                        block.succs.push((EdgeKind::Branch, *t as u64));
                    } else {
                        has_indirect = true;
                    }
                    block.succs.push((EdgeKind::Fall, next));
                    queued.insert(next);
                    leaders.push(next);
                    break;
                }
                InsnKind::Syscall if sys_term => {
                    break;
                }
                InsnKind::Call => {
                    if let Some(Operand::Mem(m)) = insn.ops.first() {
                        if let Some(t) = resolve_got(bin, m, next) {
                            let mut fixed = insn.clone();
                            fixed.ops = vec![Operand::Imm(t as i64)];
                            cache.insert(p, fixed.clone());
                            if let Some(last) = block.insns.last_mut() {
                                *last = fixed;
                            }
                        }
                    }
                    p = next;
                }
                k if stops_flow(k) => {
                    break;
                }
                _ => {
                    p = next;
                }
            }
        }
        blocks.insert(addr, block);
    }
    Function {
        addr: start,
        name,
        blocks,
        has_indirect,
        syscall_terminal: sys_term,
    }
}

pub fn explore(bin: &Binary) -> Program {
    explore_with(bin, false)
}

pub fn explore_with(bin: &Binary, syscalls_terminal: bool) -> Program {
    let mut cache: BTreeMap<u64, Insn> = BTreeMap::new();
    let mut work: VecDeque<(u64, Option<String>)> = VecDeque::new();
    for (addr, name) in bin.code_starts() {
        work.push_back((addr, name));
    }
    let mut done: HashSet<u64> = HashSet::new();
    let mut funcs = Vec::new();
    while let Some((addr, name)) = work.pop_front() {
        if done.contains(&addr) || !bin.is_exec(addr) {
            continue;
        }
        done.insert(addr);
        let f = explore_function(bin, &mut cache, addr, name, syscalls_terminal);
        for t in f.callee_targets() {
            if done.contains(&t) {
                continue;
            }
            let imported = bin
                .symbol_at(t)
                .map(|s| s.kind == crate::loader::SymKind::Import)
                .unwrap_or(false);
            if imported {
                continue;
            }
            work.push_back((t, bin.name_of(t)));
        }
        funcs.push(f);
    }
    funcs.sort_by_key(|f| f.addr);
    Program {
        funcs,
        syscall_terminal: syscalls_terminal,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::core::Cond;
    use crate::ir::{Expr, Term};

    fn push_imm32(v: u32) -> Vec<u8> {
        let mut b = vec![0x68u8];
        b.extend_from_slice(&v.to_le_bytes());
        b
    }

    fn call_rel32(from: u64, to: u64) -> Vec<u8> {
        let rel = (to as i64 - from as i64 - 5) as i32;
        let mut b = vec![0xe8u8];
        b.extend_from_slice(&rel.to_le_bytes());
        b
    }

    fn jcc_rel8(from: u64, to: u64, cond: Cond) -> Vec<u8> {
        let rel = (to as i64 - from as i64 - 2) as i8;
        vec![0x70 | cond.code(), rel as u8]
    }

    #[test]
    fn call_creates_function() {
        let base = 0x1000u64;
        let mut code: Vec<u8> = Vec::new();
        code.extend_from_slice(&call_rel32(base, base + 0x10));
        code.push(0xc3);
        while code.len() < 0x10 {
            code.push(0x90);
        }
        code.push(0x31);
        code.push(0xc0);
        code.push(0xc3);
        let bin = crate::loader::raw::parse(&code, base).unwrap();
        let prog = explore(&bin);
        assert_eq!(prog.funcs.len(), 2);
        assert_eq!(prog.funcs[0].addr, base);
        assert_eq!(prog.funcs[1].addr, base + 0x10);
        let f1 = &prog.funcs[0];
        let entry_block = f1.blocks.get(&base).unwrap();
        assert_eq!(entry_block.insns.len(), 2);
        assert!(entry_block.succs.is_empty());
    }

    #[test]
    fn conditional_split_and_join() {
        let base = 0x2000u64;
        let mut code: Vec<u8> = Vec::new();
        code.extend_from_slice(&jcc_rel8(base, base + 0x10, Cond::E));
        code.push(0x90);
        code.push(0xc3);
        while code.len() < 0x10 {
            code.push(0x90);
        }
        code.push(0x31);
        code.push(0xc0);
        code.push(0xc3);
        let bin = crate::loader::raw::parse(&code, base).unwrap();
        let prog = explore(&bin);
        assert_eq!(prog.funcs.len(), 1);
        let f = &prog.funcs[0];
        assert_eq!(f.blocks.len(), 3);
        let head = f.blocks.get(&base).unwrap();
        assert_eq!(
            head.succs,
            vec![
                (EdgeKind::Branch, base + 0x10),
                (EdgeKind::Fall, base + 0x2)
            ]
        );
        let join = f.blocks.get(&(base + 0x10)).unwrap();
        assert!(join.succs.is_empty());
    }

    #[test]
    fn jump_table_switch() {
        let base = 0x3000u64;
        let mut code: Vec<u8> = Vec::new();
        code.extend_from_slice(&[0xff, 0x24, 0xc5]);
        let table_addr = base + 0x100;
        code.extend_from_slice(&(table_addr as u32).to_le_bytes());
        let mut table = Vec::new();
        let cases = [0x4000u64, 0x4010, 0x4020];
        for c in cases {
            table.extend_from_slice(&c.to_le_bytes());
        }
        table.push(0);
        let mut bin_bytes = code;
        while bin_bytes.len() < 0x100 {
            bin_bytes.push(0xcc);
        }
        bin_bytes.extend_from_slice(&table);
        while bin_bytes.len() < 0x1030 {
            bin_bytes.push(0xcc);
        }
        let mut case_code = Vec::new();
        for _ in 0..3 {
            case_code.push(0xc3);
            case_code.extend_from_slice(&[0xcc; 0xf]);
        }
        bin_bytes.extend_from_slice(&case_code);
        let bin = crate::loader::raw::parse(&bin_bytes, base).unwrap();
        let prog = explore(&bin);
        assert_eq!(prog.funcs.len(), 1);
        let f = &prog.funcs[0];
        let head = f.blocks.get(&base).unwrap();
        assert_eq!(head.switch_targets, cases.to_vec());
        assert!(f.blocks.contains_key(&0x4000));
        assert!(f.blocks.contains_key(&0x4010));
        assert!(f.blocks.contains_key(&0x4020));
        assert!(!f.has_indirect);
    }

    #[test]
    fn two_level_jump_table() {
        let base = 0x3000u64;
        let b_addr = base + 0x20;
        let ot = base + 0x40;
        let mut code: Vec<u8> = Vec::new();
        code.extend_from_slice(&[0x48, 0x8d, 0x14, 0x85, 0x00, 0x00, 0x00, 0x00]);
        let rel1 = (ot as i64 - (base + 15) as i64) as i32;
        code.extend_from_slice(&[0x48, 0x8d, 0x05]);
        code.extend_from_slice(&rel1.to_le_bytes());
        code.extend_from_slice(&[0x8b, 0x04, 0x02]);
        code.extend_from_slice(&[0x48, 0x98]);
        let rel2 = (b_addr as i64 - (base + 27) as i64) as i32;
        code.extend_from_slice(&[0x48, 0x8d, 0x15]);
        code.extend_from_slice(&rel2.to_le_bytes());
        code.extend_from_slice(&[0x48, 0x01, 0xd0]);
        code.extend_from_slice(&[0xff, 0xe0]);
        while code.len() < 0x40 {
            code.push(0xcc);
        }
        for rel in [0i32, 4, 8] {
            code.extend_from_slice(&rel.to_le_bytes());
        }
        code.extend_from_slice(&0x7fff_ffffu32.to_le_bytes());
        while code.len() < 0x80 {
            code.push(0xcc);
        }
        let mut case_code = Vec::new();
        for _ in 0..3 {
            case_code.push(0xc3);
            case_code.extend_from_slice(&[0xcc; 3]);
        }
        code.extend_from_slice(&case_code);
        let bin = crate::loader::raw::parse(&code, base).unwrap();
        let prog = explore(&bin);
        let f = &prog.funcs[0];
        let head = f.blocks.get(&base).unwrap();
        assert_eq!(head.switch_targets, vec![b_addr, b_addr + 4, b_addr + 8]);
        assert_eq!(head.table_base, ot);
        assert!(!f.has_indirect);
        let ir = crate::ir::lift_function(f);
        let head_ir = ir.blocks.get(&base).unwrap();
        match &head_ir.term {
            Term::Switch(idx, cases, def) => {
                assert!(matches!(idx, Expr::Var(_)));
                assert_eq!(cases.len(), 3);
                assert_eq!(cases[0], (0, b_addr));
                assert_eq!(cases[2], (2, b_addr + 8));
                assert!(def.is_none());
            }
            t => panic!("expected switch term, got {t:?}"),
        }
    }

    #[test]
    fn ret_stops_and_symbols_name_functions() {
        let base = 0x5000u64;
        let code = [0xc3u8];
        let mut bin = crate::loader::raw::parse(&code, base).unwrap();
        bin.symbols.push(crate::loader::Symbol {
            name: "main_fn".into(),
            addr: base,
            size: 1,
            kind: crate::loader::SymKind::Func,
        });
        let prog = explore(&bin);
        assert_eq!(prog.funcs.len(), 1);
        assert_eq!(prog.funcs[0].name.as_deref(), Some("main_fn"));
        assert!(prog.funcs[0].blocks.get(&base).unwrap().insns[0].kind == InsnKind::Ret);
    }

    #[test]
    fn bad_insn_ends_block() {
        let base = 0x6000u64;
        let code = [0x0fu8, 0x57, 0xc3];
        let bin = crate::loader::raw::parse(&code, base).unwrap();
        let prog = explore(&bin);
        let f = &prog.funcs[0];
        let b = f.blocks.get(&base).unwrap();
        assert_eq!(b.insns[0].kind, InsnKind::Bad);
        assert_eq!(b.succs.len(), 0);
    }

    #[test]
    fn push_junk_helper() {
        assert_eq!(push_imm32(5), vec![0x68, 5, 0, 0, 0]);
    }
}
