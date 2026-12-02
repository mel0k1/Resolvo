use crate::analysis::Program;
use crate::core::InsnKind;
use crate::ir::{IRFunction, Term};
use crate::loader::Binary;
use unicorn_engine::unicorn_const::Mode;
use unicorn_engine::{Arch, Prot, RegisterX86, Unicorn};

const STACK_BASE: u64 = 0x7f00_0000_0000;
const STACK_SIZE: u64 = 0x10_0000;
const TIMEOUT_US: u64 = 1_000_000;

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

pub fn emul_pass(bin: &Binary, prog: &Program, funcs: &mut Vec<IRFunction>, notes: &mut Vec<String>) {
    let mut folded = 0usize;
    let mut tried = 0usize;
    let mut pruned = 0usize;
    for f in funcs.iter_mut() {
        let Some(af) = prog.funcs.iter().find(|a| a.addr == f.addr) else {
            continue;
        };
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
                    folded += 1;
                }
            }
        }
    }
    if folded > 0 {
        for f in funcs.iter_mut() {
            let mut reach: Vec<u64> = vec![f.addr];
            let mut seen: std::collections::HashSet<u64> = std::collections::HashSet::new();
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
        "emul: folded {folded} branches of {tried} emulated (unicorn), pruned {pruned} blocks"
    ));
}

#[cfg(test)]
mod tests {
    use super::emulate_block;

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
}
