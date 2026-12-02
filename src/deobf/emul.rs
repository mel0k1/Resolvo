use crate::analysis::Program;
use crate::core::{Insn, InsnKind};
use crate::ir::{BinOp, Expr, IRFunction, Stmt, Term};
use crate::loader::Binary;
use std::collections::HashSet;
use unicorn_engine::unicorn_const::Mode;
use unicorn_engine::{Arch, Prot, RegisterX86, Unicorn};

const STACK_BASE: u64 = 0x7f00_0000_0000;
const STACK_SIZE: u64 = 0x10_0000;
const TIMEOUT_US: u64 = 1_000_000;
const MAX_PATHS: usize = 32;
const MAX_PATH_BLOCKS: usize = 12;
const MAX_PATH_BRANCHES: usize = 3;
const MAX_EMU_RUNS: usize = 256;

fn emulable(kind: &InsnKind) -> bool {
    matches!(
        kind,
        InsnKind::Nop
            | InsnKind::Endbr
            | InsnKind::Fence
            | InsnKind::Clc
            | InsnKind::Stc
            | InsnKind::Mov
            | InsnKind::Movzx
            | InsnKind::Movsx
            | InsnKind::Movsxd
            | InsnKind::Lea
            | InsnKind::Xchg
            | InsnKind::Xadd
            | InsnKind::Push
            | InsnKind::Pop
            | InsnKind::Pushf
            | InsnKind::Popf
            | InsnKind::Add
            | InsnKind::Adc
            | InsnKind::Sub
            | InsnKind::Sbb
            | InsnKind::And
            | InsnKind::Or
            | InsnKind::Xor
            | InsnKind::Cmp
            | InsnKind::Test
            | InsnKind::Not
            | InsnKind::Neg
            | InsnKind::Mul
            | InsnKind::Imul
            | InsnKind::Inc
            | InsnKind::Dec
            | InsnKind::Shl
            | InsnKind::Shr
            | InsnKind::Sar
            | InsnKind::Rol
            | InsnKind::Ror
            | InsnKind::Shld
            | InsnKind::Shrd
            | InsnKind::Bswap
            | InsnKind::Bt
            | InsnKind::Bts
            | InsnKind::Btr
            | InsnKind::Btc
            | InsnKind::Setcc(_)
            | InsnKind::Cmov(_)
            | InsnKind::Cdqe
            | InsnKind::Cwde
            | InsnKind::Cdq
            | InsnKind::Cqo
    )
}

fn emulate_block(code: &[(u64, Vec<u8>)], insns_total: usize) -> Option<u64> {
    let start = code.first()?.0;
    let end = code.last()?.0 + code.last()?.1.len() as u64;
    let page_lo = start & !0xfff;
    let page_hi = (end + 0xfff) & !0xfff;
    let mut uc = Unicorn::new(Arch::X86, Mode::MODE_64).ok()?;
    uc.mem_map(page_lo, page_hi - page_lo, Prot::ALL).ok()?;
    uc.mem_map(STACK_BASE, STACK_SIZE, Prot::ALL).ok()?;
    for (a, b) in code {
        uc.mem_write(*a, b).ok()?;
    }
    uc.reg_write(RegisterX86::RSP, STACK_BASE + STACK_SIZE / 2)
        .ok()?;
    uc.emu_start(start, 0, TIMEOUT_US, insns_total).ok()?;
    uc.reg_read(RegisterX86::RIP).ok()
}

fn stack_slot(base: &Expr) -> Option<i64> {
    match base {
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
                BinOp::Add => Some(v),
                BinOp::Sub => Some(-v),
                _ => None,
            }
        }
        _ => None,
    }
}

fn expr_defined(e: &Expr, defs: &HashSet<u8>, stack: &HashSet<i64>) -> bool {
    match e {
        Expr::Imm(_, _) => true,
        Expr::Var(r) => defs.contains(&r.slot),
        Expr::Load(base, _) => match stack_slot(base) {
            Some(off) => stack.contains(&off),
            None => false,
        },
        Expr::Bin(_, a, b, _) => expr_defined(a, defs, stack) && expr_defined(b, defs, stack),
        Expr::Un(_, a, _) => expr_defined(a, defs, stack),
        Expr::Cast { e: a, .. } => expr_defined(a, defs, stack),
        Expr::Cond { a, b, .. } => expr_defined(a, defs, stack) && expr_defined(b, defs, stack),
    }
}

fn walk_stmts(stmts: &[Stmt], defs: &mut HashSet<u8>, stack: &mut HashSet<i64>) {
    for s in stmts {
        match s {
            Stmt::Set(r, e) => {
                if expr_defined(e, defs, stack) {
                    defs.insert(r.slot);
                } else {
                    defs.remove(&r.slot);
                }
            }
            Stmt::Store(a, _, v) => {
                if let Some(off) = stack_slot(a) {
                    if expr_defined(v, defs, stack) {
                        stack.insert(off);
                    } else {
                        stack.remove(&off);
                    }
                }
            }
            Stmt::Cmov(c, d, v) => {
                if expr_defined(c, defs, stack) && expr_defined(v, defs, stack) {
                    defs.insert(d.slot);
                } else {
                    defs.remove(&d.slot);
                }
            }
            _ => {}
        }
    }
}

fn cond_defined(block: &crate::ir::IRBlock) -> bool {
    let Term::Branch(cond, _, _) = &block.term else {
        return false;
    };
    let mut defs = HashSet::new();
    let mut stack = HashSet::new();
    walk_stmts(&block.stmts, &mut defs, &mut stack);
    expr_defined(cond, &defs, &stack)
}

fn raw_clean(insns: &[Insn], is_target: bool) -> bool {
    if insns.is_empty() {
        return false;
    }
    for i in &insns[..insns.len() - 1] {
        if !emulable(&i.kind) {
            return false;
        }
    }
    let last = &insns[insns.len() - 1].kind;
    if is_target {
        matches!(last, InsnKind::Jcc(_))
    } else {
        matches!(last, InsnKind::Jcc(_) | InsnKind::Jmp) || emulable(last)
    }
}

fn term_succs(term: &Term) -> Vec<u64> {
    match term {
        Term::Goto(t) => vec![*t],
        Term::Fall(t) => vec![*t],
        Term::Branch(_, t, fl) => vec![*t, *fl],
        _ => Vec::new(),
    }
}

fn emulate_path(
    bin: &Binary,
    prog: &Program,
    f: &IRFunction,
    path: &[u64],
    lo: u64,
    hi: u64,
) -> Option<u64> {
    let page_lo = lo & !0xfff;
    let page_hi = (hi + 0xfff) & !0xfff;
    let mut uc = Unicorn::new(Arch::X86, Mode::MODE_64).ok()?;
    uc.mem_map(page_lo, page_hi - page_lo, Prot::ALL).ok()?;
    uc.mem_map(STACK_BASE, STACK_SIZE, Prot::ALL).ok()?;
    for af in prog.funcs.iter() {
        for ab in af.blocks.values() {
            for i in &ab.insns {
                if let Some(bytes) = bin.read(i.addr, i.len as usize) {
                    uc.mem_write(i.addr, &bytes).ok()?;
                }
            }
        }
    }
    uc.reg_write(RegisterX86::RSP, STACK_BASE + STACK_SIZE / 2)
        .ok()?;
    let mut defs = HashSet::new();
    let mut stack = HashSet::new();
    for (i, &a) in path.iter().enumerate() {
        let ab = prog
            .funcs
            .iter()
            .find(|af| af.addr == f.addr)
            .and_then(|af| af.blocks.get(&a))?;
        let rb = f.blocks.get(&a)?;
        walk_stmts(&rb.stmts, &mut defs, &mut stack);
        if i + 1 == path.len() {
            let Term::Branch(cond, _, _) = &rb.term else {
                return None;
            };
            if !expr_defined(cond, &defs, &stack) {
                return None;
            }
        }
        uc.emu_start(a, 0, TIMEOUT_US, ab.insns.len()).ok()?;
        let rip = uc.reg_read(RegisterX86::RIP).ok()?;
        if i + 1 < path.len() {
            if rip != path[i + 1] {
                return None;
            }
        } else {
            return Some(rip);
        }
    }
    None
}

fn emulate_paths(
    bin: &Binary,
    prog: &Program,
    f: &IRFunction,
    target: u64,
    lo: u64,
    hi: u64,
    budget: &mut usize,
) -> Option<u64> {
    let mut directions: Vec<u64> = Vec::new();
    let mut work: Vec<(Vec<u64>, usize)> = vec![(vec![f.addr], 0)];
    let mut enumerated = 0usize;
    while let Some((path, branches)) = work.pop() {
        if enumerated >= MAX_PATHS || *budget == 0 {
            break;
        }
        let last = *path.last().unwrap();
        if last == target {
            enumerated += 1;
            let clean = path.iter().all(|&a| {
                let raw_ok = prog
                    .funcs
                    .iter()
                    .find(|af| af.addr == f.addr)
                    .and_then(|af| af.blocks.get(&a))
                    .map(|ab| raw_clean(&ab.insns, a == target))
                    .unwrap_or(false);
                raw_ok && f.blocks.contains_key(&a)
            });
            if !clean {
                continue;
            }
            *budget -= 1;
            if let Some(d) = emulate_path(bin, prog, f, &path, lo, hi) {
                directions.push(d);
            }
            continue;
        }
        if path.len() >= MAX_PATH_BLOCKS || branches >= MAX_PATH_BRANCHES {
            continue;
        }
        let Some(nb) = f.blocks.get(&last) else {
            continue;
        };
        let adds_branch = |a: u64| -> usize {
            match f.blocks.get(&a).map(|b| &b.term) {
                Some(Term::Branch(_, _, _)) => 1,
                _ => 0,
            }
        };
        let succs = term_succs(&nb.term);
        for t in succs {
            if path.contains(&t) {
                continue;
            }
            let mut np = path.clone();
            np.push(t);
            work.push((np, branches + adds_branch(t)));
        }
    }
    if directions.is_empty() {
        return None;
    }
    if directions.iter().all(|&d| d == directions[0]) {
        Some(directions[0])
    } else {
        None
    }
}

pub fn emul_pass(bin: &Binary, prog: &Program, funcs: &mut Vec<IRFunction>, notes: &mut Vec<String>) {
    let mut folded = 0usize;
    let mut tried = 0usize;
    let mut path_targets = 0usize;
    let mut budget = MAX_EMU_RUNS;
    let mut pruned = 0usize;
    for f in funcs.iter_mut() {
        let Some(af) = prog.funcs.iter().find(|a| a.addr == f.addr) else {
            continue;
        };
        let mut folded_local: HashSet<u64> = HashSet::new();
        for (&addr, block) in f.blocks.iter_mut() {
            let Term::Branch(_, t, fl) = block.term else {
                continue;
            };
            let Some(ab) = af.blocks.get(&addr) else {
                continue;
            };
            if ab.insns.is_empty() {
                continue;
            }
            if !matches!(ab.insns.last().unwrap().kind, InsnKind::Jcc(_)) {
                continue;
            }
            if !ab.insns[..ab.insns.len() - 1].iter().all(|i| emulable(&i.kind)) {
                continue;
            }
            if !cond_defined(block) {
                continue;
            }
            let mut code: Vec<(u64, Vec<u8>)> = Vec::new();
            let mut ok = true;
            for i in &ab.insns {
                match bin.read(i.addr, i.len as usize) {
                    Some(b) => code.push((i.addr, b)),
                    None => {
                        ok = false;
                        break;
                    }
                }
            }
            if !ok {
                continue;
            }
            tried += 1;
            if let Some(taken) = emulate_block(&code, ab.insns.len()) {
                if taken == t || taken == fl {
                    block.term = Term::Goto(taken);
                    folded_local.insert(addr);
                    folded += 1;
                }
            }
        }
        if budget > 0 && f.blocks.len() > 1 {
            let candidates: Vec<u64> = f
                .blocks
                .iter()
                .filter(|(a, b)| {
                    matches!(b.term, Term::Branch(_, _, _))
                        && !folded_local.contains(a)
                        && **a != f.addr
                })
                .map(|(a, _)| *a)
                .collect();
            let lo = af
                .blocks
                .values()
                .flat_map(|b| b.insns.iter())
                .map(|i| i.addr)
                .min()
                .unwrap_or(0);
            let hi = af
                .blocks
                .values()
                .flat_map(|b| b.insns.iter())
                .map(|i| i.addr + i.len as u64)
                .max()
                .unwrap_or(0);
            for addr in candidates {
                path_targets += 1;
                if let Some(dir) = emulate_paths(bin, prog, f, addr, lo, hi, &mut budget) {
                    if let Some(b) = f.blocks.get_mut(&addr) {
                        b.term = Term::Goto(dir);
                        folded += 1;
                    }
                }
            }
        }
    }
    if folded > 0 {
        for f in funcs.iter_mut() {
            let mut reach: Vec<u64> = vec![f.addr];
            let mut seen: HashSet<u64> = HashSet::new();
            while let Some(a) = reach.pop() {
                if !seen.insert(a) {
                    continue;
                }
                if let Some(b) = f.blocks.get(&a) {
                    match &b.term {
                        Term::Goto(t) => reach.push(*t),
                        Term::Branch(_, t, fl) => {
                            reach.push(*t);
                            reach.push(*fl);
                        }
                        Term::Switch(_, ts, d) => {
                            reach.extend(ts.iter().map(|(_, a)| *a));
                            if let Some(d) = d {
                                reach.push(*d);
                            }
                        }
                        Term::Fall(t) => reach.push(*t),
                        _ => {}
                    }
                }
            }
            let before = f.blocks.len();
            f.blocks.retain(|a, _| seen.contains(a));
            pruned += before - f.blocks.len();
        }
    }
    notes.push(format!(
        "emul: folded {folded} branches ({tried} block-local, {path_targets} path targets), pruned {pruned} blocks"
    ));
}

#[cfg(test)]
mod tests {
    use super::emulate_block;
    use crate::analysis::explore;
    use crate::deobf::emul::emul_pass;
    use crate::ir::lift_function;
    use crate::loader::raw;

    #[test]
    fn folds_deterministic_branch() {
        let code = [
            0xb8, 0x56, 0x34, 0x12, 0x00, 0xc1, 0xc0, 0x03, 0x85, 0xc0, 0x74, 0x02, 0x90, 0x90,
        ];
        let pieces = vec![(0x1000, code.to_vec())];
        assert_eq!(emulate_block(&pieces, 4), Some(0x100c));
    }

    #[test]
    fn skips_unknown_memory() {
        let code = [0x8b, 0x04, 0x25, 0x00, 0x00, 0x40, 0x00, 0x85, 0xc0, 0x74, 0x02];
        let pieces = vec![(0x1000, code.to_vec())];
        assert_eq!(emulate_block(&pieces, 3), None);
    }

    #[test]
    fn self_loop_branch_resolves_to_its_target() {
        let code = [0x85, 0xc0, 0x74, 0xfc];
        let pieces = vec![(0x1000, code.to_vec())];
        assert_eq!(emulate_block(&pieces, 2), Some(0x1000));
    }

    fn run_emul(code: &[u8], base: u64) -> crate::ir::IRFunction {
        let bin = raw::parse(code, base).unwrap();
        let prog = explore(&bin);
        let mut funcs: Vec<crate::ir::IRFunction> = prog.funcs.iter().map(lift_function).collect();
        let mut notes = Vec::new();
        emul_pass(&bin, &prog, &mut funcs, &mut notes);
        funcs.remove(0)
    }

    #[test]
    fn arg_check_branch_is_never_folded() {
        let base = 0x4000u64;
        let code = [0x48, 0x85, 0xff, 0x74, 0x05, 0xb8, 0x3c, 0x00, 0x00, 0x00, 0x0f, 0x05, 0xc3];
        let f = run_emul(&code, base);
        let b = f.block(base).unwrap();
        assert!(matches!(b.term, crate::ir::Term::Branch(_, _, _)), "{:?}", b.term);
    }

    #[test]
    fn self_computed_branch_folds_block_local() {
        let base = 0x4100u64;
        let code = [
            0xb8, 0x25, 0x00, 0x00, 0x00, 0x85, 0xc0, 0x74, 0x05, 0xb8, 0x3c, 0x00, 0x00, 0x00,
            0x0f, 0x05, 0xc3,
        ];
        let f = run_emul(&code, base);
        let b = f.block(base).unwrap();
        assert!(matches!(b.term, crate::ir::Term::Goto(_)), "{:?}", b.term);
    }

    #[test]
    fn path_emulation_folds_cross_block_predicate() {
        let base = 0x4200u64;
        let code = [
            0xb8, 0x25, 0x00, 0x00, 0x00, 0xeb, 0x02, 0x90, 0x90, 0x85, 0xc0, 0x74, 0x07, 0xb8,
            0x3c, 0x00, 0x00, 0x00, 0x0f, 0x05, 0xc3,
        ];
        let f = run_emul(&code, base);
        let b = f.block(base + 9).unwrap();
        assert!(matches!(b.term, crate::ir::Term::Goto(_)), "{:?}", b.term);
    }
}
