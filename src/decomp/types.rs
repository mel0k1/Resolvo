use crate::ir::*;
use std::collections::{HashMap, HashSet};

const ARG_SLOTS: [u8; 6] = [7, 6, 2, 1, 8, 9];
pub(crate) const ABI_SLOTS: [u8; 6] = [7, 6, 2, 1, 8, 9];

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ArgType {
    Ptr,
    U8,
    U16,
    U32,
    U64,
}

impl ArgType {
    pub fn name(self) -> &'static str {
        match self {
            ArgType::Ptr => "char *",
            ArgType::U8 => "uint8_t",
            ArgType::U16 => "uint16_t",
            ArgType::U32 => "uint32_t",
            ArgType::U64 => "uint64_t",
        }
    }
}

#[derive(Clone)]
pub struct Sig {
    pub args: Vec<u8>,
    pub ret: bool,
    pub arg_types: Vec<ArgType>,
}

fn scan_reads(e: &Expr, defined: &HashSet<u8>, args: &mut Vec<u8>) {
    match e {
        Expr::Var(r) => {
            if r.slot < 16
                && ARG_SLOTS.contains(&r.slot)
                && !defined.contains(&r.slot)
                && !args.contains(&r.slot)
            {
                args.push(r.slot);
            }
        }
        Expr::Load(a, _) => scan_reads(a, defined, args),
        Expr::Bin(_, a, b, _) => {
            scan_reads(a, defined, args);
            scan_reads(b, defined, args);
        }
        Expr::Un(_, a, _) => scan_reads(a, defined, args),
        Expr::Cast { e: a, .. } => scan_reads(a, defined, args),
        Expr::Cond { a, b, .. } => {
            scan_reads(a, defined, args);
            scan_reads(b, defined, args);
        }
        Expr::Imm(_, _) => {}
    }
}

fn record_width(e: &Expr, widths: &mut HashMap<u8, HashSet<u8>>, forced: Option<u8>) {
    match e {
        Expr::Var(r) => {
            if ARG_SLOTS.contains(&r.slot) {
                widths
                    .entry(r.slot)
                    .or_default()
                    .insert(forced.unwrap_or(r.size));
            }
        }
        Expr::Load(a, _) => record_width(a, widths, forced),
        Expr::Bin(_, a, b, _) => {
            record_width(a, widths, forced);
            record_width(b, widths, forced);
        }
        Expr::Un(_, a, _) => record_width(a, widths, forced),
        Expr::Cast { e: a, from, to, .. } => {
            let w = (*from).min(*to);
            record_width(a, widths, Some(w));
        }
        Expr::Cond { a, b, .. } => {
            record_width(a, widths, forced);
            record_width(b, widths, forced);
        }
        Expr::Imm(_, _) => {}
    }
}

fn mark_addr_vars(e: &Expr, ptrs: &mut HashSet<u8>, ptr_stacks: &mut HashSet<i64>) {
    match e {
        Expr::Var(r) => {
            if r.slot < 16 {
                ptrs.insert(r.slot);
            }
        }
        Expr::Bin(BinOp::Mul, _, _, _) => {}
        Expr::Load(inner, _) => {
            if let Some(off) = stack_off_of(inner) {
                ptr_stacks.insert(off);
            }
            mark_addr_vars(inner, ptrs, ptr_stacks);
        }
        Expr::Bin(_, a, b, _) => {
            mark_addr_vars(a, ptrs, ptr_stacks);
            mark_addr_vars(b, ptrs, ptr_stacks);
        }
        Expr::Un(_, a, _) => mark_addr_vars(a, ptrs, ptr_stacks),
        Expr::Cast { e: a, .. } => mark_addr_vars(a, ptrs, ptr_stacks),
        Expr::Cond { a, b, .. } => {
            mark_addr_vars(a, ptrs, ptr_stacks);
            mark_addr_vars(b, ptrs, ptr_stacks);
        }
        Expr::Imm(_, _) => {}
    }
}

fn stack_off_of(e: &Expr) -> Option<i64> {
    match e {
        Expr::Var(r) if r.slot == 4 || r.slot == 5 => Some(0),
        Expr::Bin(op, a, b, _) => {
            let (r, v) = match (&**a, &**b) {
                (Expr::Var(r), Expr::Imm(v, _)) => (r, *v),
                _ => return None,
            };
            if r.slot != 4 && r.slot != 5 {
                return None;
            }
            match op {
                crate::ir::BinOp::Add => Some(v),
                crate::ir::BinOp::Sub => Some(-v),
                _ => None,
            }
        }
        _ => None,
    }
}

fn mark_load_bases(e: &Expr, ptrs: &mut HashSet<u8>, ptr_stacks: &mut HashSet<i64>) {
    match e {
        Expr::Load(base, _) => {
            mark_addr_vars(base, ptrs, ptr_stacks);
            mark_load_bases(base, ptrs, ptr_stacks);
        }
        Expr::Bin(_, a, b, _) => {
            mark_load_bases(a, ptrs, ptr_stacks);
            mark_load_bases(b, ptrs, ptr_stacks);
        }
        Expr::Un(_, a, _) => mark_load_bases(a, ptrs, ptr_stacks),
        Expr::Cast { e: a, .. } => mark_load_bases(a, ptrs, ptr_stacks),
        Expr::Cond { a, b, .. } => {
            mark_load_bases(a, ptrs, ptr_stacks);
            mark_load_bases(b, ptrs, ptr_stacks);
        }
        _ => {}
    }
}

pub fn signature(f: &IRFunction) -> Sig {
    let mut defined: HashSet<u8> = HashSet::new();
    let mut args: Vec<u8> = Vec::new();
    let mut ret = false;
    let mut widths: HashMap<u8, HashSet<u8>> = HashMap::new();
    let mut ptrs: HashSet<u8> = HashSet::new();
    let mut ptr_stacks: HashSet<i64> = HashSet::new();
    let mut aliases: Vec<(u8, u8)> = Vec::new();
    let mut stack_pairs: Vec<(u8, i64)> = Vec::new();
    let mut blocks: Vec<&IRBlock> = f.blocks.values().collect();
    blocks.sort_by_key(|b| b.addr);
    for b in blocks {
        for s in &b.stmts {
            match s {
                Stmt::Set(r, e) => {
                    scan_reads(e, &defined, &mut args);
                    record_width(e, &mut widths, None);
                    mark_load_bases(e, &mut ptrs, &mut ptr_stacks);
                    if let Expr::Load(base, 8) = e {
                        if let Some(off) = stack_off_of(base) {
                            stack_pairs.push((r.slot, off));
                        }
                    }
                    if let Expr::Var(src) = e {
                        if r.size == 8 && src.size == 8 && r.slot < 32 && src.slot < 32 {
                            aliases.push((r.slot, src.slot));
                        }
                    }
                    if r.slot < 32 {
                        defined.insert(r.slot);
                    }
                    if r.slot == 0 || r.slot == crate::core::XMM_BASE {
                        ret = true;
                    }
                }
                Stmt::Op(r, _) => {
                    if r.slot < 32 {
                        defined.insert(r.slot);
                        if r.slot == 0 {
                            ret = true;
                        }
                    }
                    if r.slot == crate::core::XMM_BASE {
                        ret = true;
                    }
                }
                Stmt::Store(a, sz_opt, v) => {
                    scan_reads(a, &defined, &mut args);
                    scan_reads(v, &defined, &mut args);
                    mark_addr_vars(a, &mut ptrs, &mut ptr_stacks);
                    record_width(v, &mut widths, Some(*sz_opt));
                    mark_load_bases(v, &mut ptrs, &mut ptr_stacks);
                    if let Some(off) = stack_off_of(a) {
                        if let Expr::Var(sl) = v {
                            if sl.size == 8 {
                                stack_pairs.push((sl.slot, off));
                            }
                        }
                    }
                }
                Stmt::Cmov(c, d, v) => {
                    scan_reads(c, &defined, &mut args);
                    scan_reads(v, &defined, &mut args);
                    record_width(v, &mut widths, None);
                    if d.slot < 32 {
                        defined.insert(d.slot);
                        if d.slot == 0 {
                            ret = true;
                        }
                    }
                }
                Stmt::Call(_, _) | Stmt::Raw(_) | Stmt::Nop => {}
            }
        }
        match &b.term {
            Term::Branch(c, _, _) => {
                scan_reads(c, &defined, &mut args);
                record_width(c, &mut widths, None);
            }
            Term::Switch(idx, _, _) => {
                scan_reads(idx, &defined, &mut args);
                record_width(idx, &mut widths, None);
            }
            Term::Ret(Some(v)) => {
                scan_reads(v, &defined, &mut args);
                record_width(v, &mut widths, None);
                mark_load_bases(v, &mut ptrs, &mut ptr_stacks);
            }
            _ => {}
        }
    }
    loop {
        let mut changed = false;
        for (d, s) in &aliases {
            if ptrs.contains(d) && !ptrs.contains(s) {
                ptrs.insert(*s);
                changed = true;
            }
            if ptrs.contains(s) && !ptrs.contains(d) {
                ptrs.insert(*d);
                changed = true;
            }
        }
        for (sl, off) in &stack_pairs {
            if ptrs.contains(sl) && !ptr_stacks.contains(off) {
                ptr_stacks.insert(*off);
                changed = true;
            }
            if ptr_stacks.contains(off) && !ptrs.contains(sl) {
                ptrs.insert(*sl);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    args.sort_by_key(|slot| {
        ABI_SLOTS
            .iter()
            .position(|&s| s == *slot)
            .unwrap_or(usize::MAX)
    });
    let arg_types = args
        .iter()
        .map(|slot| {
            if ptrs.contains(slot) {
                ArgType::Ptr
            } else {
                match widths.get(slot) {
                    Some(sizes) if !sizes.is_empty() && sizes.iter().all(|&s| s == 1) => {
                        ArgType::U8
                    }
                    Some(sizes) if !sizes.is_empty() && sizes.iter().all(|&s| s == 2) => {
                        ArgType::U16
                    }
                    Some(sizes) if !sizes.is_empty() && sizes.iter().all(|&s| s == 4) => {
                        ArgType::U32
                    }
                    _ => ArgType::U64,
                }
            }
        })
        .collect();
    Sig {
        args,
        ret,
        arg_types,
    }
}

pub fn ret_with_ext_calls(f: &mut IRFunction, names: &HashMap<u64, String>) {
    if f.has_ret {
        return;
    }
    let mut calls_ret = false;
    for b in f.blocks.values() {
        for s in &b.stmts {
            if let Stmt::Call(Some(t), None) = s {
                if let Some(name) = names.get(t) {
                    if let Some(ext) = crate::decomp::ext::lookup(name) {
                        if ext.ret != crate::decomp::ext::CType::Void {
                            calls_ret = true;
                        }
                    }
                }
            }
        }
    }
    if calls_ret {
        f.has_ret = true;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::core::{Cond, Reg};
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

    #[test]
    fn pointer_through_alias() {
        let f = irf(
            vec![
                Stmt::Set(Reg::new(0, 8), Expr::var(Reg::new(7, 8))),
                Stmt::Store(Expr::var(Reg::new(0, 8)), 1, Expr::imm(0, 1)),
            ],
            Term::Ret(Some(Expr::var(Reg::new(0, 8)))),
        );
        let sig = signature(&f);
        assert_eq!(sig.args, vec![7]);
        assert_eq!(sig.arg_types, vec![ArgType::Ptr]);
    }

    #[test]
    fn pointer_direct_store() {
        let f = irf(
            vec![Stmt::Store(Expr::var(Reg::new(6, 8)), 4, Expr::imm(1, 4))],
            Term::Ret(None),
        );
        let sig = signature(&f);
        assert_eq!(sig.args, vec![6]);
        assert_eq!(sig.arg_types, vec![ArgType::Ptr]);
    }

    #[test]
    fn byte_only_arg_is_u8() {
        let f = irf(
            vec![Stmt::Set(Reg::new(0, 1), Expr::var(Reg::new(7, 1)))],
            Term::Ret(Some(Expr::var(Reg::new(0, 1)))),
        );
        let sig = signature(&f);
        assert_eq!(sig.args, vec![7]);
        assert_eq!(sig.arg_types, vec![ArgType::U8]);
    }

    #[test]
    fn dword_only_arg_is_u32() {
        let f = irf(
            vec![Stmt::Set(Reg::new(0, 8), Expr::var(Reg::new(6, 4)))],
            Term::Ret(Some(Expr::var(Reg::new(0, 8)))),
        );
        let sig = signature(&f);
        assert_eq!(sig.args, vec![6]);
        assert_eq!(sig.arg_types, vec![ArgType::U32]);
    }

    #[test]
    fn plain_arith_arg_is_u64() {
        let f = irf(
            vec![Stmt::Set(
                Reg::new(0, 8),
                Expr::Bin(
                    crate::ir::BinOp::Add,
                    Box::new(Expr::var(Reg::new(2, 8))),
                    Box::new(Expr::imm(5, 8)),
                    8,
                ),
            )],
            Term::Ret(Some(Expr::var(Reg::new(0, 8)))),
        );
        let sig = signature(&f);
        assert_eq!(sig.args, vec![2]);
        assert_eq!(sig.arg_types, vec![ArgType::U64]);
    }

    #[test]
    fn flag_slot_never_becomes_arg() {
        let zf = crate::ir::flag_reg(crate::ir::FLAG_ZF);
        let f = irf(
            vec![Stmt::Set(
                zf,
                Expr::Cond {
                    c: Cond::E,
                    a: Box::new(Expr::var(Reg::new(7, 8))),
                    b: Box::new(Expr::imm(0, 8)),
                },
            )],
            Term::Branch(Expr::var(zf), 0x1010, 0x1005),
        );
        let sig = signature(&f);
        assert_eq!(sig.args, vec![7]);
        assert_eq!(sig.arg_types, vec![ArgType::U64]);
    }
}
