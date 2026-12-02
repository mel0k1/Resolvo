
use crate::ir::*;
use std::collections::HashSet;

const ARG_SLOTS: [u8; 6] = [7, 6, 2, 1, 8, 9];

pub struct Sig {
    pub args: Vec<u8>,
    pub ret: bool,
}

fn scan_reads(e: &Expr, defined: &HashSet<u8>, args: &mut Vec<u8>) {
    match e {
        Expr::Var(r) => {
            if r.slot < 16 && ARG_SLOTS.contains(&r.slot) && !defined.contains(&r.slot) {
                if !args.contains(&r.slot) {
                    args.push(r.slot);
                }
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

pub fn signature(f: &IRFunction) -> Sig {
    let mut defined: HashSet<u8> = HashSet::new();
    let mut args: Vec<u8> = Vec::new();
    let mut ret = false;
    let mut blocks: Vec<&IRBlock> = f.blocks.values().collect();
    blocks.sort_by_key(|b| b.addr);
    for b in blocks {
        for s in &b.stmts {
            match s {
                Stmt::Set(r, e) => {
                    scan_reads(e, &defined, &mut args);
                    if r.slot < 16 {
                        defined.insert(r.slot);
                    }
                    if r.slot == 0 {
                        ret = true;
                    }
                }
                Stmt::Store(a, _, v) => {
                    scan_reads(a, &defined, &mut args);
                    scan_reads(v, &defined, &mut args);
                }
                Stmt::Cmov(c, d, v) => {
                    scan_reads(c, &defined, &mut args);
                    scan_reads(v, &defined, &mut args);
                    if d.slot < 16 {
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
            Term::Branch(c, _, _) => scan_reads(c, &defined, &mut args),
            Term::Switch(idx, _, _) => scan_reads(idx, &defined, &mut args),
            Term::Ret(Some(v)) => scan_reads(v, &defined, &mut args),
            _ => {}
        }
    }
    Sig { args, ret }
}
