use crate::core::{FLAG_BASE, RIP_SLOT};
use crate::ir::{BinOp, Expr, IRFunction, Stmt, Term};
use std::collections::{BTreeMap, HashMap, HashSet};

pub const FRAME_SLOTS: [u8; 2] = [4, 5];

#[derive(Clone, Copy, Debug)]
pub struct Field {
    pub size: u8,
    pub is_ptr: bool,
}

#[derive(Clone, Debug, Default)]
pub struct StructDef {
    pub fields: BTreeMap<i64, Field>,
}

#[derive(Clone, Debug, Default)]
pub struct FrameInfo {
    pub locals: BTreeMap<i64, Field>,
    pub structs: BTreeMap<u8, StructDef>,
    pub canonical: HashMap<u8, u8>,
}

pub fn local_name(off: i64) -> String {
    if off < 0 {
        format!("stk_m{:x}", -off)
    } else {
        format!("stk_{off:x}")
    }
}

pub fn field_name(off: i64) -> String {
    if off < 0 {
        format!("f_m{:x}", -off)
    } else {
        format!("f_{off:x}")
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum FieldKey {
    Frame(i64),
    Base(u8, i64),
}

fn base_usable(slot: u8) -> bool {
    slot != RIP_SLOT && slot < FLAG_BASE || slot >= 40
}

pub fn addr_base(e: &Expr) -> Option<(u8, i64)> {
    match e {
        Expr::Var(r) => base_usable(r.slot).then_some((r.slot, 0)),
        Expr::Cast { e: inner, .. } => addr_base(inner),
        Expr::Bin(op, a, b, _) => {
            let (slot, v) = match (&**a, &**b) {
                (Expr::Var(r), Expr::Imm(v, _)) => (r.slot, *v),
                (Expr::Imm(v, _), Expr::Var(r)) if *op == BinOp::Add => (r.slot, *v),
                _ => return None,
            };
            if !base_usable(slot) {
                return None;
            }
            match op {
                BinOp::Add => Some((slot, v)),
                BinOp::Sub => Some((slot, -v)),
                _ => None,
            }
        }
        _ => None,
    }
}

fn key_of(slot: u8, off: i64) -> FieldKey {
    if FRAME_SLOTS.contains(&slot) {
        FieldKey::Frame(off)
    } else {
        FieldKey::Base(slot, off)
    }
}

fn mark_addr_vars(e: &Expr, ptrs: &mut HashSet<u8>) {
    match e {
        Expr::Var(r) => {
            ptrs.insert(r.slot);
        }
        Expr::Bin(BinOp::Mul, _, _, _) => {}
        Expr::Load(inner, _) => mark_addr_vars(inner, ptrs),
        Expr::Bin(_, a, b, _) => {
            mark_addr_vars(a, ptrs);
            mark_addr_vars(b, ptrs);
        }
        Expr::Un(_, a, _) => mark_addr_vars(a, ptrs),
        Expr::Cast { e: a, .. } => mark_addr_vars(a, ptrs),
        Expr::Cond { a, b, .. } => {
            mark_addr_vars(a, ptrs);
            mark_addr_vars(b, ptrs);
        }
        Expr::Imm(_, _) => {}
    }
}

fn visit_loads(e: &Expr, out: &mut Vec<(FieldKey, u8)>, ptrs: &mut HashSet<u8>) {
    match e {
        Expr::Load(addr, sz) => {
            if let Some((slot, off)) = addr_base(addr) {
                out.push((key_of(slot, off), *sz));
            }
            mark_addr_vars(addr, ptrs);
            visit_loads(addr, out, ptrs);
        }
        Expr::Bin(_, a, b, _) => {
            visit_loads(a, out, ptrs);
            visit_loads(b, out, ptrs);
        }
        Expr::Un(_, a, _) => visit_loads(a, out, ptrs),
        Expr::Cast { e: a, .. } => visit_loads(a, out, ptrs),
        Expr::Cond { a, b, .. } => {
            visit_loads(a, out, ptrs);
            visit_loads(b, out, ptrs);
        }
        Expr::Var(_) | Expr::Imm(_, _) => {}
    }
}

struct Collector {
    sizes: HashMap<FieldKey, HashSet<u8>>,
    ptr_regs: HashSet<u8>,
    reads: Vec<(FieldKey, u8)>,
    writes: Vec<(FieldKey, u8)>,
    aliases: Vec<(u8, u8)>,
}

impl Collector {
    fn new() -> Collector {
        Collector {
            sizes: HashMap::new(),
            ptr_regs: HashSet::new(),
            reads: Vec::new(),
            writes: Vec::new(),
            aliases: Vec::new(),
        }
    }

    fn scan_stmt(&mut self, s: &Stmt) {
        match s {
            Stmt::Set(r, e) => {
                let mut loads = Vec::new();
                visit_loads(e, &mut loads, &mut self.ptr_regs);
                for (k, sz) in loads {
                    self.sizes.entry(k).or_default().insert(sz);
                }
                if let Expr::Load(addr, _) = e {
                    if let Some((slot, off)) = addr_base(addr) {
                        self.reads.push((key_of(slot, off), r.slot));
                    }
                }
                if let Expr::Var(src) = e {
                    if r.size == 8 && src.size == 8 && r.slot < 32 && src.slot < 32 {
                        self.aliases.push((r.slot, src.slot));
                    }
                }
            }
            Stmt::Store(addr, sz, v) => {
                mark_addr_vars(addr, &mut self.ptr_regs);
                let mut vloads = Vec::new();
                visit_loads(v, &mut vloads, &mut self.ptr_regs);
                for (k, lsz) in vloads {
                    self.sizes.entry(k).or_default().insert(lsz);
                }
                if let Some((slot, off)) = addr_base(addr) {
                    self.sizes.entry(key_of(slot, off)).or_default().insert(*sz);
                    if let Expr::Var(src) = v {
                        if src.size == 8 && src.slot != slot {
                            self.writes.push((key_of(slot, off), src.slot));
                        }
                    }
                }
            }
            Stmt::Cmov(_, d, v) => {
                let mut loads = Vec::new();
                visit_loads(v, &mut loads, &mut self.ptr_regs);
                for (k, sz) in loads {
                    self.sizes.entry(k).or_default().insert(sz);
                }
                if let Expr::Load(addr, _) = v {
                    if let Some((slot, off)) = addr_base(addr) {
                        self.reads.push((key_of(slot, off), d.slot));
                    }
                }
            }
            _ => {}
        }
    }

    fn scan_term(&mut self, t: &Term) {
        let loads = match t {
            Term::Branch(c, _, _) | Term::Switch(c, _, _) => {
                let mut v = Vec::new();
                visit_loads(c, &mut v, &mut self.ptr_regs);
                v
            }
            Term::Ret(Some(v)) => {
                let mut r = Vec::new();
                visit_loads(v, &mut r, &mut self.ptr_regs);
                r
            }
            _ => Vec::new(),
        };
        for (k, sz) in loads {
            self.sizes.entry(k).or_default().insert(sz);
        }
    }
}

fn parent_of(map: &mut HashMap<u8, u8>, mut x: u8) -> u8 {
    while let Some(&p) = map.get(&x) {
        if p == x {
            return x;
        }
        x = p;
    }
    map.insert(x, x);
    x
}

fn union_slots(map: &mut HashMap<u8, u8>, a: u8, b: u8) {
    let ra = parent_of(map, a);
    let rb = parent_of(map, b);
    if ra != rb {
        let (lo, hi) = (ra.min(rb), ra.max(rb));
        map.insert(hi, lo);
    }
}

pub fn infer(f: &IRFunction) -> FrameInfo {
    let mut c = Collector::new();
    for b in f.blocks.values() {
        for s in &b.stmts {
            c.scan_stmt(s);
        }
        c.scan_term(&b.term);
    }

    let mut uf: HashMap<u8, u8> = HashMap::new();
    for (d, s) in &c.aliases {
        union_slots(&mut uf, *d, *s);
    }
    let mut comps: HashMap<u8, Vec<u8>> = HashMap::new();
    let mut all_slots: Vec<u8> = c
        .sizes
        .iter()
        .filter_map(|(k, _)| match *k {
            FieldKey::Base(s, _) => Some(s),
            _ => None,
        })
        .collect();
    for (d, s) in &c.aliases {
        all_slots.push(*d);
        all_slots.push(*s);
    }
    all_slots.retain(|s| *s < FLAG_BASE);
    all_slots.sort_unstable();
    all_slots.dedup();
    for s in &all_slots {
        let r = parent_of(&mut uf, *s);
        comps.entry(r).or_default().push(*s);
    }
    for v in comps.values_mut() {
        v.sort_unstable();
    }

    let mut ptr_regs = c.ptr_regs.clone();
    let mut field_ptr: HashMap<FieldKey, bool> = HashMap::new();
    loop {
        let mut changed = false;
        let mut expanded: HashSet<u8> = HashSet::new();
        for s in &ptr_regs {
            if *s < FLAG_BASE {
                let r = parent_of(&mut uf, *s);
                expanded.insert(r);
                if let Some(group) = comps.get(&r) {
                    for g in group {
                        expanded.insert(*g);
                    }
                }
            }
        }
        for (k, reg) in &c.writes {
            if expanded.contains(reg) && !field_ptr.get(k).copied().unwrap_or(false) {
                field_ptr.insert(*k, true);
                changed = true;
            }
        }
        for (k, reg) in &c.reads {
            if expanded.contains(reg) && !field_ptr.get(k).copied().unwrap_or(false) {
                field_ptr.insert(*k, true);
                changed = true;
            }
        }
        for (k, reg) in &c.reads {
            if field_ptr.get(k).copied().unwrap_or(false) && !ptr_regs.contains(reg) {
                ptr_regs.insert(*reg);
                changed = true;
            }
        }
        for (k, reg) in &c.writes {
            if field_ptr.get(k).copied().unwrap_or(false) && !ptr_regs.contains(reg) {
                ptr_regs.insert(*reg);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    let mut out = FrameInfo::default();
    for (k, sizes) in c.sizes.iter() {
        if let FieldKey::Frame(o) = *k {
            if sizes.len() == 1 {
                out.locals.insert(
                    o,
                    Field {
                        size: *sizes.iter().next().unwrap(),
                        is_ptr: field_ptr.get(k).copied().unwrap_or(false),
                    },
                );
            }
        }
    }

    for (root, slots) in &comps {
        let mut merged: BTreeMap<i64, (HashSet<u8>, bool)> = BTreeMap::new();
        for s in slots {
            for (k, sizes) in c.sizes.iter() {
                if let FieldKey::Base(bs, off) = *k {
                    if bs == *s {
                        let e = merged.entry(off).or_default();
                        e.0.extend(sizes);
                        if field_ptr.get(k).copied().unwrap_or(false) {
                            e.1 = true;
                        }
                    }
                }
            }
        }
        let real: Vec<(i64, u8, bool)> = merged
            .into_iter()
            .filter(|(_, (sz, _))| sz.len() == 1)
            .map(|(off, (sz, p))| (off, *sz.iter().next().unwrap(), p))
            .collect();
        let worth = real.len() >= 2 || (real.len() == 1 && real[0].2);
        if worth {
            let mut def = StructDef::default();
            for (off, size, p) in real {
                def.fields.insert(off, Field { size, is_ptr: p });
            }
            out.structs.insert(*root, def);
            for s in slots {
                out.canonical.insert(*s, *root);
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::core::Reg;
    use crate::ir::IRBlock;
    use std::collections::BTreeMap;

    fn irf(stmts: Vec<Stmt>, term: Term) -> IRFunction {
        let mut blocks = BTreeMap::new();
        blocks.insert(
            0x1000u64,
            IRBlock {
                addr: 0x1000,
                stmts,
                term,
            },
        );
        IRFunction {
            addr: 0x1000,
            name: None,
            blocks,
            has_indirect: false,
            has_ret: true,
        }
    }

    fn rsp_plus(off: i64) -> Expr {
        Expr::bin(BinOp::Add, Expr::var(Reg::new(4, 8)), Expr::imm(off, 8), 8)
    }

    #[test]
    fn frame_local_with_pointer_value() {
        let f = irf(
            vec![
                Stmt::Store(rsp_plus(8), 8, Expr::var(Reg::new(7, 8))),
                Stmt::Store(rsp_plus(0x10), 4, Expr::imm(5, 4)),
                Stmt::Set(
                    Reg::new(0, 8),
                    Expr::Load(Box::new(Expr::var(Reg::new(7, 8))), 1),
                ),
            ],
            Term::Ret(None),
        );
        let fi = infer(&f);
        assert_eq!(fi.locals.get(&8).unwrap().size, 8);
        assert!(fi.locals.get(&8).unwrap().is_ptr);
        assert_eq!(fi.locals.get(&0x10).unwrap().size, 4);
        assert!(!fi.locals.get(&0x10).unwrap().is_ptr);
        assert!(fi.structs.is_empty());
    }

    #[test]
    fn mixed_sizes_offset_stays_raw() {
        let f = irf(
            vec![
                Stmt::Store(rsp_plus(8), 8, Expr::imm(1, 8)),
                Stmt::Store(rsp_plus(8), 4, Expr::imm(2, 4)),
            ],
            Term::Ret(None),
        );
        let fi = infer(&f);
        assert!(fi.locals.get(&8).is_none());
    }

    #[test]
    fn pointer_base_fields_become_struct() {
        let rdi = Reg::new(7, 8);
        let f = irf(
            vec![
                Stmt::Set(
                    Reg::new(0, 8),
                    Expr::Load(
                        Box::new(Expr::bin(BinOp::Add, Expr::var(rdi), Expr::imm(0, 8), 8)),
                        4,
                    ),
                ),
                Stmt::Set(
                    Reg::new(2, 8),
                    Expr::Load(
                        Box::new(Expr::bin(BinOp::Add, Expr::var(rdi), Expr::imm(8, 8), 8)),
                        8,
                    ),
                ),
            ],
            Term::Ret(None),
        );
        let fi = infer(&f);
        let s = fi.structs.get(&7).unwrap();
        assert_eq!(s.fields.get(&0).unwrap().size, 4);
        assert_eq!(s.fields.get(&8).unwrap().size, 8);
        assert_eq!(fi.canonical.get(&7), Some(&7));
    }

    #[test]
    fn struct_field_ptr_through_load_use() {
        let rdi = Reg::new(7, 8);
        let f = irf(
            vec![
                Stmt::Set(
                    Reg::new(0, 8),
                    Expr::Load(
                        Box::new(Expr::bin(BinOp::Add, Expr::var(rdi), Expr::imm(0, 8), 8)),
                        8,
                    ),
                ),
                Stmt::Store(Expr::var(Reg::new(0, 8)), 1, Expr::imm(0, 1)),
            ],
            Term::Ret(None),
        );
        let fi = infer(&f);
        let s = fi.structs.get(&7).unwrap();
        assert!(s.fields.get(&0).unwrap().is_ptr);
    }

    #[test]
    fn alias_merges_field_maps() {
        let rdi = Reg::new(7, 8);
        let f = irf(
            vec![
                Stmt::Set(Reg::new(14, 8), Expr::var(rdi)),
                Stmt::Set(
                    Reg::new(0, 8),
                    Expr::Load(
                        Box::new(Expr::bin(BinOp::Add, Expr::var(rdi), Expr::imm(0, 8), 8)),
                        4,
                    ),
                ),
                Stmt::Set(
                    Reg::new(2, 8),
                    Expr::Load(
                        Box::new(Expr::bin(
                            BinOp::Add,
                            Expr::var(Reg::new(14, 8)),
                            Expr::imm(4, 8),
                            8,
                        )),
                        8,
                    ),
                ),
            ],
            Term::Ret(None),
        );
        let fi = infer(&f);
        assert!(fi.structs.get(&7).is_some());
        assert_eq!(fi.canonical.get(&14), Some(&7));
        let s = fi.structs.get(&7).unwrap();
        assert_eq!(s.fields.get(&0).unwrap().size, 4);
        assert_eq!(s.fields.get(&4).unwrap().size, 8);
    }

    #[test]
    fn single_non_ptr_field_stays_raw() {
        let rdi = Reg::new(7, 8);
        let f = irf(
            vec![Stmt::Set(
                Reg::new(0, 8),
                Expr::Load(
                    Box::new(Expr::bin(BinOp::Add, Expr::var(rdi), Expr::imm(0x18, 8), 8)),
                    4,
                ),
            )],
            Term::Ret(None),
        );
        let fi = infer(&f);
        assert!(fi.structs.is_empty());
    }
}
