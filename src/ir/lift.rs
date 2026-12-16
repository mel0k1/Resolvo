use super::*;
use crate::analysis::{Block, Function};
use crate::core::{Cond, Insn, InsnKind, MemOperand, Operand, Reg, RIP_SLOT};

const TEMP_BASE: u8 = 40;
const TEMP_MAX: u8 = 16;

struct Lifter {
    out: Vec<Stmt>,
    temp_count: u8,
}

impl Lifter {
    fn temp(&mut self, size: u8) -> Option<Reg> {
        if self.temp_count >= TEMP_MAX {
            return None;
        }
        let r = Reg::new(TEMP_BASE + self.temp_count, size);
        self.temp_count += 1;
        Some(r)
    }

    fn emit(&mut self, s: Stmt) {
        self.out.push(s);
    }
}

enum FlagCtx {
    Cmp {
        a: Expr,
        b: Expr,
        s: u8,
    },
    Logic {
        r: Expr,
    },
    Arith {
        r: Expr,
        a: Expr,
        b: Expr,
        s: u8,
        add: bool,
    },
    Inc {
        a: Expr,
        r: Expr,
        s: u8,
    },
    Dec {
        a: Expr,
        r: Expr,
        s: u8,
    },
    Neg {
        a: Expr,
        s: u8,
    },
    Shift {
        r: Expr,
    },
}

fn bool_not(e: Expr) -> Expr {
    let s = e.size();
    Expr::un(UnOp::Not, e, s)
}

fn bool_or(a: Expr, b: Expr) -> Expr {
    let s = a.size().max(b.size());
    Expr::bin(BinOp::Or, a, b, s)
}

fn bool_xor(a: Expr, b: Expr) -> Expr {
    let s = a.size().max(b.size());
    Expr::bin(BinOp::Xor, a, b, s)
}

fn bool_and(a: Expr, b: Expr) -> Expr {
    let s = a.size().max(b.size());
    Expr::bin(BinOp::And, a, b, s)
}

fn flag_read(cond: Cond) -> Expr {
    let zf = Expr::var(flag_reg(FLAG_ZF));
    let cf = Expr::var(flag_reg(FLAG_CF));
    let sf = Expr::var(flag_reg(FLAG_SF));
    let of = Expr::var(flag_reg(FLAG_OF));
    let pf = Expr::var(flag_reg(FLAG_PF));
    match cond {
        Cond::E => zf,
        Cond::Ne => bool_not(zf),
        Cond::B => cf,
        Cond::Ae => bool_not(cf),
        Cond::S => sf,
        Cond::Ns => bool_not(sf),
        Cond::O => of,
        Cond::No => bool_not(of),
        Cond::P => pf,
        Cond::Np => bool_not(pf),
        Cond::Be => bool_or(cf, zf),
        Cond::A => bool_not(bool_or(cf, zf)),
        Cond::L => bool_xor(sf, of),
        Cond::Ge => bool_not(bool_xor(sf, of)),
        Cond::Le => bool_or(bool_xor(sf, of), zf),
        Cond::G => bool_not(bool_or(bool_xor(sf, of), zf)),
    }
}

fn refine(ctx: &FlagCtx, cond: Cond) -> Option<Expr> {
    match ctx {
        FlagCtx::Cmp { a, b, .. } => match cond {
            Cond::O | Cond::No | Cond::P | Cond::Np => None,
            _ => Some(Expr::cond(cond, a.clone(), b.clone())),
        },
        FlagCtx::Logic { r } => {
            let z = Expr::imm(0, r.size());
            match cond {
                Cond::E => Some(Expr::cond(Cond::E, r.clone(), z)),
                Cond::Ne => Some(Expr::cond(Cond::Ne, r.clone(), z)),
                Cond::S => Some(Expr::cond(Cond::L, r.clone(), z)),
                Cond::Ns => Some(Expr::cond(Cond::Ge, r.clone(), z)),
                Cond::B => Some(Expr::imm(0, 1)),
                Cond::Ae => Some(Expr::imm(1, 1)),
                Cond::O => Some(Expr::imm(0, 1)),
                Cond::No => Some(Expr::imm(1, 1)),
                Cond::Be => Some(Expr::cond(Cond::Be, r.clone(), z)),
                Cond::A => Some(Expr::cond(Cond::A, r.clone(), z)),
                Cond::L => Some(Expr::cond(Cond::L, r.clone(), z)),
                Cond::Ge => Some(Expr::cond(Cond::Ge, r.clone(), z)),
                Cond::Le => Some(Expr::cond(Cond::Le, r.clone(), z)),
                Cond::G => Some(Expr::cond(Cond::G, r.clone(), z)),
                Cond::P | Cond::Np => None,
            }
        }
        FlagCtx::Arith { r, a, b, s, add } => {
            let z = Expr::imm(0, *s);
            match cond {
                Cond::E => Some(Expr::cond(Cond::E, r.clone(), z)),
                Cond::Ne => Some(Expr::cond(Cond::Ne, r.clone(), z)),
                Cond::S => Some(Expr::cond(Cond::L, r.clone(), z)),
                Cond::Ns => Some(Expr::cond(Cond::Ge, r.clone(), z)),
                Cond::B => {
                    if *add {
                        Some(Expr::cond(Cond::B, r.clone(), a.clone()))
                    } else {
                        Some(Expr::cond(Cond::B, a.clone(), b.clone()))
                    }
                }
                Cond::Ae => {
                    if *add {
                        Some(Expr::cond(Cond::Ae, r.clone(), a.clone()))
                    } else {
                        Some(Expr::cond(Cond::Ae, a.clone(), b.clone()))
                    }
                }
                Cond::Be => {
                    if *add {
                        Some(Expr::cond(Cond::Be, r.clone(), a.clone()))
                    } else {
                        Some(Expr::cond(Cond::Be, a.clone(), b.clone()))
                    }
                }
                Cond::A => {
                    if *add {
                        Some(Expr::cond(Cond::A, r.clone(), a.clone()))
                    } else {
                        Some(Expr::cond(Cond::A, a.clone(), b.clone()))
                    }
                }
                Cond::L => Some(Expr::cond(
                    Cond::L,
                    if *add {
                        bool_and(
                            Expr::bin(BinOp::Xor, a.clone(), r.clone(), *s),
                            Expr::bin(BinOp::Xor, b.clone(), r.clone(), *s),
                        )
                    } else {
                        bool_and(
                            Expr::bin(BinOp::Xor, a.clone(), b.clone(), *s),
                            Expr::bin(BinOp::Xor, a.clone(), r.clone(), *s),
                        )
                    },
                    Expr::imm(sign_mask(*s), *s),
                )),
                Cond::Ge => Some(Expr::cond(
                    Cond::Ge,
                    if *add {
                        bool_and(
                            Expr::bin(BinOp::Xor, a.clone(), r.clone(), *s),
                            Expr::bin(BinOp::Xor, b.clone(), r.clone(), *s),
                        )
                    } else {
                        bool_and(
                            Expr::bin(BinOp::Xor, a.clone(), b.clone(), *s),
                            Expr::bin(BinOp::Xor, a.clone(), r.clone(), *s),
                        )
                    },
                    Expr::imm(sign_mask(*s), *s),
                )),
                _ => None,
            }
        }
        FlagCtx::Inc { a, r, s } => {
            let z = Expr::imm(0, *s);
            match cond {
                Cond::E => Some(Expr::cond(Cond::E, r.clone(), z)),
                Cond::Ne => Some(Expr::cond(Cond::Ne, r.clone(), z)),
                Cond::S => Some(Expr::cond(Cond::L, r.clone(), z)),
                Cond::Ns => Some(Expr::cond(Cond::Ge, r.clone(), z)),
                Cond::O => Some(Expr::cond(
                    Cond::E,
                    a.clone(),
                    Expr::imm(umax_value(*s), *s),
                )),
                Cond::No => Some(Expr::cond(
                    Cond::Ne,
                    a.clone(),
                    Expr::imm(umax_value(*s), *s),
                )),
                _ => None,
            }
        }
        FlagCtx::Dec { a, r, s } => {
            let z = Expr::imm(0, *s);
            match cond {
                Cond::E => Some(Expr::cond(Cond::E, r.clone(), z)),
                Cond::Ne => Some(Expr::cond(Cond::Ne, r.clone(), z)),
                Cond::S => Some(Expr::cond(Cond::L, r.clone(), z)),
                Cond::Ns => Some(Expr::cond(Cond::Ge, r.clone(), z)),
                Cond::O => Some(Expr::cond(Cond::E, a.clone(), Expr::imm(min_value(*s), *s))),
                Cond::No => Some(Expr::cond(
                    Cond::Ne,
                    a.clone(),
                    Expr::imm(min_value(*s), *s),
                )),
                _ => None,
            }
        }
        FlagCtx::Neg { a, s } => {
            let z = Expr::imm(0, *s);
            match cond {
                Cond::E => Some(Expr::cond(Cond::E, a.clone(), z)),
                Cond::Ne => Some(Expr::cond(Cond::Ne, a.clone(), z)),
                Cond::B => Some(Expr::cond(Cond::Ne, a.clone(), z)),
                Cond::Ae => Some(Expr::cond(Cond::E, a.clone(), z)),
                _ => None,
            }
        }
        FlagCtx::Shift { r } => {
            let z = Expr::imm(0, r.size());
            match cond {
                Cond::B => Some(Expr::var(flag_reg(FLAG_CF))),
                Cond::Ae => Some(bool_not(Expr::var(flag_reg(FLAG_CF)))),
                Cond::E => Some(Expr::cond(Cond::E, r.clone(), z)),
                Cond::Ne => Some(Expr::cond(Cond::Ne, r.clone(), z)),
                Cond::S => Some(Expr::cond(Cond::L, r.clone(), z)),
                Cond::Ns => Some(Expr::cond(Cond::Ge, r.clone(), z)),
                _ => None,
            }
        }
    }
}

fn flag_defs(ctx: &FlagCtx) -> Vec<Stmt> {
    let cf = flag_reg(FLAG_CF);
    let zf = flag_reg(FLAG_ZF);
    let sf = flag_reg(FLAG_SF);
    let of = flag_reg(FLAG_OF);
    match ctx {
        FlagCtx::Cmp { a, b, s } => {
            let r = Expr::bin(BinOp::Sub, a.clone(), b.clone(), *s);
            vec![
                Stmt::Set(cf, Expr::cond(Cond::B, a.clone(), b.clone())),
                Stmt::Set(zf, Expr::cond(Cond::E, a.clone(), b.clone())),
                Stmt::Set(sf, Expr::cond(Cond::L, r.clone(), Expr::imm(0, *s))),
                Stmt::Set(
                    of,
                    Expr::cond(
                        Cond::L,
                        bool_and(
                            Expr::bin(BinOp::Xor, a.clone(), b.clone(), *s),
                            Expr::bin(BinOp::Xor, a.clone(), r, *s),
                        ),
                        Expr::imm(sign_mask(*s), *s),
                    ),
                ),
            ]
        }
        FlagCtx::Logic { r } => vec![
            Stmt::Set(cf, Expr::imm(0, 1)),
            Stmt::Set(of, Expr::imm(0, 1)),
            Stmt::Set(zf, Expr::cond(Cond::E, r.clone(), Expr::imm(0, r.size()))),
            Stmt::Set(sf, Expr::cond(Cond::L, r.clone(), Expr::imm(0, r.size()))),
        ],
        FlagCtx::Arith { r, a, b, s, add } => {
            let cfe = if *add {
                Expr::cond(Cond::B, r.clone(), a.clone())
            } else {
                Expr::cond(Cond::B, a.clone(), b.clone())
            };
            let ofe = Expr::cond(
                Cond::L,
                if *add {
                    bool_and(
                        Expr::bin(BinOp::Xor, a.clone(), r.clone(), *s),
                        Expr::bin(BinOp::Xor, b.clone(), r.clone(), *s),
                    )
                } else {
                    bool_and(
                        Expr::bin(BinOp::Xor, a.clone(), b.clone(), *s),
                        Expr::bin(BinOp::Xor, a.clone(), r.clone(), *s),
                    )
                },
                Expr::imm(sign_mask(*s), *s),
            );
            vec![
                Stmt::Set(cf, cfe),
                Stmt::Set(zf, Expr::cond(Cond::E, r.clone(), Expr::imm(0, *s))),
                Stmt::Set(sf, Expr::cond(Cond::L, r.clone(), Expr::imm(0, *s))),
                Stmt::Set(of, ofe),
            ]
        }
        FlagCtx::Inc { a, r, s } => vec![
            Stmt::Set(zf, Expr::cond(Cond::E, r.clone(), Expr::imm(0, *s))),
            Stmt::Set(sf, Expr::cond(Cond::L, r.clone(), Expr::imm(0, *s))),
            Stmt::Set(
                of,
                Expr::cond(Cond::E, a.clone(), Expr::imm(umax_value(*s), *s)),
            ),
        ],
        FlagCtx::Dec { a, r, s } => vec![
            Stmt::Set(zf, Expr::cond(Cond::E, r.clone(), Expr::imm(0, *s))),
            Stmt::Set(sf, Expr::cond(Cond::L, r.clone(), Expr::imm(0, *s))),
            Stmt::Set(
                of,
                Expr::cond(Cond::E, a.clone(), Expr::imm(min_value(*s), *s)),
            ),
        ],
        FlagCtx::Neg { a, s } => vec![
            Stmt::Set(cf, Expr::cond(Cond::Ne, a.clone(), Expr::imm(0, *s))),
            Stmt::Set(zf, Expr::cond(Cond::E, a.clone(), Expr::imm(0, *s))),
            Stmt::Set(sf, Expr::cond(Cond::L, a.clone(), Expr::imm(0, *s))),
            Stmt::Set(
                of,
                Expr::cond(Cond::E, a.clone(), Expr::imm(min_value(*s), *s)),
            ),
        ],
        FlagCtx::Shift { r } => vec![
            Stmt::Set(cf, Expr::var(flag_reg(FLAG_CF))),
            Stmt::Set(zf, Expr::cond(Cond::E, r.clone(), Expr::imm(0, r.size()))),
            Stmt::Set(sf, Expr::cond(Cond::L, r.clone(), Expr::imm(0, r.size()))),
        ],
    }
}

fn addr_expr(m: &MemOperand, next_addr: u64) -> Expr {
    let mut parts: Vec<Expr> = Vec::new();
    if let Some(b) = &m.base {
        if b.slot == RIP_SLOT {
            parts.push(Expr::imm((next_addr as i64).wrapping_add(m.disp), 8));
        } else {
            parts.push(Expr::var(*b));
        }
    }
    if let Some(i) = &m.index {
        let idx = Expr::var(*i);
        let scaled = if m.scale == 1 {
            idx
        } else {
            Expr::bin(BinOp::Mul, idx, Expr::imm(m.scale as i64, 8), 8)
        };
        parts.push(scaled);
    }
    let has_imm_part = parts.iter().any(|p| matches!(p, Expr::Imm(_, _)));
    if ((m.disp != 0 && !has_imm_part) || parts.is_empty()) && (m.disp != 0 || parts.is_empty()) {
        parts.push(Expr::imm(m.disp, 8));
    }
    let mut iter = parts.into_iter();
    let first = iter.next().unwrap_or(Expr::imm(0, 8));
    iter.fold(first, |acc, e| Expr::bin(BinOp::Add, acc, e, 8))
}

fn read_operand(op: &Operand, next_addr: u64, size: u8) -> Expr {
    match op {
        Operand::Reg(r) => Expr::var(*r),
        Operand::Imm(v) => Expr::imm(mask_value(*v, size), size),
        Operand::Mem(m) => Expr::Load(Box::new(addr_expr(m, next_addr)), m.size),
    }
}

fn write_target(lf: &mut Lifter, op0: &Operand, next: u64, val: Expr) {
    match op0 {
        Operand::Reg(d) => lf.emit(Stmt::Set(*d, val)),
        Operand::Mem(m) => lf.emit(Stmt::Store(addr_expr(m, next), m.size, val)),
        _ => {}
    }
}

fn lift_insn(lf: &mut Lifter, insn: &Insn, next: u64) -> Option<FlagCtx> {
    match &insn.kind {
        InsnKind::Mov => {
            let dst = match &insn.ops[0] {
                Operand::Reg(r) => *r,
                _ => Reg::new(0, 8),
            };
            let val = read_operand(&insn.ops[1], next, dst.size);
            write_target(lf, &insn.ops[0], next, val);
            None
        }
        InsnKind::Movzx => {
            let dst = match &insn.ops[0] {
                Operand::Reg(r) => *r,
                _ => Reg::new(0, 8),
            };
            let src = read_operand(&insn.ops[1], next, insn.ops[1].size().max(1));
            let from = src.size();
            write_target(
                lf,
                &insn.ops[0],
                next,
                Expr::cast(src, from, dst.size, false),
            );
            None
        }
        InsnKind::Movsx | InsnKind::Movsxd => {
            let dst = match &insn.ops[0] {
                Operand::Reg(r) => *r,
                _ => Reg::new(0, 8),
            };
            let src = read_operand(&insn.ops[1], next, insn.ops[1].size().max(1));
            let from = src.size();
            write_target(
                lf,
                &insn.ops[0],
                next,
                Expr::cast(src, from, dst.size, true),
            );
            None
        }
        InsnKind::Movss
        | InsnKind::Movsd
        | InsnKind::Movaps
        | InsnKind::Movapd
        | InsnKind::Movups
        | InsnKind::Movupd
        | InsnKind::VMovss
        | InsnKind::VMovsd
        | InsnKind::VMovaps
        | InsnKind::VMovapd
        | InsnKind::VMovups
        | InsnKind::VMovupd => {
            match (&insn.ops[0], &insn.ops[1]) {
                (Operand::Reg(d), src) => {
                    let val = read_operand(src, next, src.size().max(1));
                    lf.emit(Stmt::Set(*d, val));
                }
                (dst @ Operand::Mem(_), Operand::Reg(s)) => {
                    write_target(lf, dst, next, Expr::var(*s));
                }
                _ => lf.emit(Stmt::Raw(insn.to_string())),
            }
            None
        }
        InsnKind::Pxor | InsnKind::Xorps | InsnKind::Vpxor | InsnKind::Vxorps => {
            let dst = match &insn.ops[0] {
                Operand::Reg(r) => *r,
                _ => {
                    lf.emit(Stmt::Raw(insn.to_string()));
                    return None;
                }
            };
            let s1 = read_operand(&insn.ops[1], next, insn.ops[1].size().max(1));
            let s2 = match insn.ops.get(2) {
                Some(o) => read_operand(o, next, o.size().max(1)),
                None => read_operand(&insn.ops[1], next, insn.ops[1].size().max(1)),
            };
            if s1 == s2 {
                lf.emit(Stmt::Set(dst, Expr::imm(0, dst.size)));
            } else {
                lf.emit(Stmt::Set(dst, Expr::bin(BinOp::Xor, s1, s2, dst.size)));
            }
            None
        }
        InsnKind::Sse(_) => {
            if let Operand::Reg(d) = &insn.ops[0] {
                let mnem = insn.kind.mnemonic();
                let args = insn.ops[1..]
                    .iter()
                    .map(|o| o.to_string())
                    .collect::<Vec<_>>()
                    .join(", ");
                lf.emit(Stmt::Op(*d, format!("{mnem} {args}")));
            } else {
                lf.emit(Stmt::Raw(insn.to_string()));
            }
            None
        }
        InsnKind::Lea => {
            let dst = match &insn.ops[0] {
                Operand::Reg(r) => *r,
                _ => Reg::new(0, 8),
            };
            if let Operand::Mem(m) = &insn.ops[1] {
                lf.emit(Stmt::Set(dst, addr_expr(m, next)));
            }
            None
        }
        InsnKind::Xchg => {
            let va = read_operand(&insn.ops[0], next, insn.ops[0].size().max(1));
            let vb = read_operand(&insn.ops[1], next, insn.ops[1].size().max(1));
            let size = va.size().max(vb.size());
            if let Some(t) = lf.temp(size) {
                lf.emit(Stmt::Set(t, va));
                write_target(lf, &insn.ops[0], next, vb);
                write_target(lf, &insn.ops[1], next, Expr::var(t));
            } else {
                lf.emit(Stmt::Raw(insn.to_string()));
            }
            None
        }
        InsnKind::Push => {
            let val = read_operand(&insn.ops[0], next, 8);
            let rsp = Reg::new(4, 8);
            let slot = Expr::bin(BinOp::Sub, Expr::var(rsp), Expr::imm(8, 8), 8);
            lf.emit(Stmt::Store(slot.clone(), 8, val));
            lf.emit(Stmt::Set(rsp, slot));
            None
        }
        InsnKind::Pop => {
            let rsp = Reg::new(4, 8);
            let val = Expr::Load(Box::new(Expr::var(rsp)), 8);
            if let Operand::Reg(d) = &insn.ops[0] {
                lf.emit(Stmt::Set(*d, val));
            }
            lf.emit(Stmt::Set(
                rsp,
                Expr::bin(BinOp::Add, Expr::var(rsp), Expr::imm(8, 8), 8),
            ));
            None
        }
        InsnKind::Pushf | InsnKind::Popf => {
            lf.emit(Stmt::Raw(insn.to_string()));
            None
        }
        InsnKind::Add
        | InsnKind::Sub
        | InsnKind::And
        | InsnKind::Or
        | InsnKind::Xor
        | InsnKind::Adc
        | InsnKind::Sbb
        | InsnKind::Cmp => {
            let kind = insn.kind.clone();
            let size = insn.ops[0].size().max(1);
            let a = read_operand(&insn.ops[0], next, size);
            let b = read_operand(&insn.ops[1], next, size);
            match kind {
                InsnKind::Cmp => Some(FlagCtx::Cmp { a, b, s: size }),
                InsnKind::Adc => {
                    let r = Expr::bin(
                        BinOp::Add,
                        Expr::bin(BinOp::Add, a, b, size),
                        Expr::var(flag_reg(FLAG_CF)),
                        size,
                    );
                    write_target(lf, &insn.ops[0], next, r);
                    None
                }
                InsnKind::Sbb => {
                    let r = Expr::bin(
                        BinOp::Sub,
                        Expr::bin(BinOp::Sub, a, b, size),
                        Expr::var(flag_reg(FLAG_CF)),
                        size,
                    );
                    write_target(lf, &insn.ops[0], next, r);
                    None
                }
                _ => {
                    let op = match kind {
                        InsnKind::Add => BinOp::Add,
                        InsnKind::Sub => BinOp::Sub,
                        InsnKind::And => BinOp::And,
                        InsnKind::Or => BinOp::Or,
                        _ => BinOp::Xor,
                    };
                    let add = kind == InsnKind::Add;
                    let is_logic = matches!(kind, InsnKind::And | InsnKind::Or | InsnKind::Xor);
                    let (ta, tr) = match (lf.temp(size), lf.temp(size)) {
                        (Some(x), Some(y)) => (x, y),
                        _ => {
                            let r = Expr::bin(op, a, b, size);
                            write_target(lf, &insn.ops[0], next, r);
                            return None;
                        }
                    };
                    if is_logic {
                        let r = Expr::bin(op, a, b, size);
                        lf.emit(Stmt::Set(tr, r.clone()));
                        let ctx = FlagCtx::Logic { r: Expr::var(tr) };
                        for d in flag_defs(&ctx) {
                            lf.emit(d);
                        }
                        write_target(lf, &insn.ops[0], next, Expr::var(tr));
                        return Some(ctx);
                    }
                    lf.emit(Stmt::Set(ta, a.clone()));
                    let r = Expr::bin(op, Expr::var(ta), b.clone(), size);
                    lf.emit(Stmt::Set(tr, r.clone()));
                    let ctx = FlagCtx::Arith {
                        r: Expr::var(tr),
                        a: Expr::var(ta),
                        b: b.clone(),
                        s: size,
                        add,
                    };
                    for d in flag_defs(&ctx) {
                        lf.emit(d);
                    }
                    write_target(lf, &insn.ops[0], next, Expr::var(tr));
                    Some(ctx)
                }
            }
        }
        InsnKind::Test => {
            let size = insn.ops[0].size().max(1);
            let a = read_operand(&insn.ops[0], next, size);
            let b = read_operand(&insn.ops[1], next, size);
            match lf.temp(size) {
                Some(tr) => {
                    let r = Expr::bin(BinOp::And, a, b, size);
                    lf.emit(Stmt::Set(tr, r.clone()));
                    let ctx = FlagCtx::Logic { r: Expr::var(tr) };
                    for d in flag_defs(&ctx) {
                        lf.emit(d);
                    }
                    Some(ctx)
                }
                None => Some(FlagCtx::Logic {
                    r: Expr::bin(BinOp::And, a, b, size),
                }),
            }
        }
        InsnKind::Not => {
            let size = insn.ops[0].size().max(1);
            let a = read_operand(&insn.ops[0], next, size);
            let r = Expr::un(UnOp::Not, a, size);
            write_target(lf, &insn.ops[0], next, r);
            None
        }
        InsnKind::Neg => {
            let size = insn.ops[0].size().max(1);
            let a = read_operand(&insn.ops[0], next, size);
            match (lf.temp(size), lf.temp(size)) {
                (Some(ta), Some(tr)) => {
                    lf.emit(Stmt::Set(ta, a.clone()));
                    let r = Expr::un(UnOp::Neg, Expr::var(ta), size);
                    lf.emit(Stmt::Set(tr, r));
                    let ctx = FlagCtx::Neg {
                        a: Expr::var(ta),
                        s: size,
                    };
                    for d in flag_defs(&ctx) {
                        lf.emit(d);
                    }
                    write_target(lf, &insn.ops[0], next, Expr::var(tr));
                    Some(FlagCtx::Neg {
                        a: Expr::var(ta),
                        s: size,
                    })
                }
                _ => {
                    let r = Expr::un(UnOp::Neg, a, size);
                    write_target(lf, &insn.ops[0], next, r);
                    None
                }
            }
        }
        InsnKind::Inc => {
            let size = insn.ops[0].size().max(1);
            let a = read_operand(&insn.ops[0], next, size);
            match (lf.temp(size), lf.temp(size)) {
                (Some(ta), Some(tr)) => {
                    lf.emit(Stmt::Set(ta, a));
                    lf.emit(Stmt::Set(
                        tr,
                        Expr::bin(BinOp::Add, Expr::var(ta), Expr::imm(1, size), size),
                    ));
                    let ctx = FlagCtx::Inc {
                        a: Expr::var(ta),
                        r: Expr::var(tr),
                        s: size,
                    };
                    for d in flag_defs(&ctx) {
                        lf.emit(d);
                    }
                    write_target(lf, &insn.ops[0], next, Expr::var(tr));
                    Some(ctx)
                }
                _ => {
                    let r = Expr::bin(BinOp::Add, a, Expr::imm(1, size), size);
                    write_target(lf, &insn.ops[0], next, r);
                    None
                }
            }
        }
        InsnKind::Dec => {
            let size = insn.ops[0].size().max(1);
            let a = read_operand(&insn.ops[0], next, size);
            match (lf.temp(size), lf.temp(size)) {
                (Some(ta), Some(tr)) => {
                    lf.emit(Stmt::Set(ta, a));
                    lf.emit(Stmt::Set(
                        tr,
                        Expr::bin(BinOp::Sub, Expr::var(ta), Expr::imm(1, size), size),
                    ));
                    let ctx = FlagCtx::Dec {
                        a: Expr::var(ta),
                        r: Expr::var(tr),
                        s: size,
                    };
                    for d in flag_defs(&ctx) {
                        lf.emit(d);
                    }
                    write_target(lf, &insn.ops[0], next, Expr::var(tr));
                    Some(ctx)
                }
                _ => {
                    let r = Expr::bin(BinOp::Sub, a, Expr::imm(1, size), size);
                    write_target(lf, &insn.ops[0], next, r);
                    None
                }
            }
        }
        InsnKind::Mul => {
            let size = insn.ops[0].size().max(1);
            let src = read_operand(&insn.ops[0], next, size);
            let zsrc = Expr::cast(src, size, 8, false);
            let zax = Expr::var(Reg::new(0, 8));
            let prod = Expr::bin(BinOp::Mul, zax, zsrc, 8);
            match lf.temp(8) {
                Some(tp) => {
                    lf.emit(Stmt::Set(tp, prod));
                    if size <= 4 {
                        lf.emit(Stmt::Set(
                            Reg::new(0, size),
                            Expr::cast(Expr::var(tp), 8, size, false),
                        ));
                        lf.emit(Stmt::Set(
                            Reg::new(2, size),
                            Expr::cast(
                                Expr::bin(
                                    BinOp::Shr,
                                    Expr::var(tp),
                                    Expr::imm(size as i64 * 8, 8),
                                    8,
                                ),
                                8,
                                size,
                                false,
                            ),
                        ));
                    } else {
                        lf.emit(Stmt::Set(Reg::new(0, 8), Expr::var(tp)));
                        lf.emit(Stmt::Raw("rdx = high(product)".into()));
                    }
                }
                None => {
                    if size <= 4 {
                        lf.emit(Stmt::Set(
                            Reg::new(0, size),
                            Expr::cast(prod.clone(), 8, size, false),
                        ));
                        lf.emit(Stmt::Raw(insn.to_string()));
                    } else {
                        lf.emit(Stmt::Set(Reg::new(0, 8), prod));
                        lf.emit(Stmt::Raw("rdx = high(product)".into()));
                    }
                }
            }
            None
        }
        InsnKind::Imul => {
            let size = insn.ops[0].size().max(1);
            if insn.ops.len() >= 3 {
                let dst = match &insn.ops[0] {
                    Operand::Reg(r) => *r,
                    _ => Reg::new(0, size),
                };
                let src = read_operand(&insn.ops[1], next, dst.size);
                let imm = read_operand(&insn.ops[2], next, dst.size);
                lf.emit(Stmt::Set(dst, Expr::bin(BinOp::Mul, src, imm, dst.size)));
            } else if insn.ops.len() == 2 {
                let dst = match &insn.ops[0] {
                    Operand::Reg(r) => *r,
                    _ => Reg::new(0, size),
                };
                let src = read_operand(&insn.ops[1], next, dst.size);
                let r = Expr::bin(BinOp::Mul, Expr::var(dst), src, dst.size);
                write_target(lf, &insn.ops[0], next, r);
            } else {
                let src = read_operand(&insn.ops[0], next, size);
                let ssrc = Expr::cast(src, size, 8, true);
                let sax = Expr::var(Reg::new(0, 8));
                let prod = Expr::bin(BinOp::Mul, sax, ssrc, 8);
                match lf.temp(8) {
                    Some(tp) => {
                        lf.emit(Stmt::Set(tp, prod));
                        if size <= 4 {
                            lf.emit(Stmt::Set(
                                Reg::new(0, size),
                                Expr::cast(Expr::var(tp), 8, size, true),
                            ));
                            lf.emit(Stmt::Set(
                                Reg::new(2, size),
                                Expr::cast(
                                    Expr::bin(
                                        BinOp::Sar,
                                        Expr::var(tp),
                                        Expr::imm(size as i64 * 8, 8),
                                        8,
                                    ),
                                    8,
                                    size,
                                    true,
                                ),
                            ));
                        } else {
                            lf.emit(Stmt::Set(Reg::new(0, 8), Expr::var(tp)));
                            lf.emit(Stmt::Raw("rdx = high(product)".into()));
                        }
                    }
                    None => {
                        lf.emit(Stmt::Raw(insn.to_string()));
                    }
                }
            }
            None
        }
        InsnKind::Div | InsnKind::Idiv => {
            let size = insn.ops[0].size().max(1);
            let src = read_operand(&insn.ops[0], next, size);
            match lf.temp(size) {
                Some(ta) => {
                    lf.emit(Stmt::Set(ta, Expr::var(Reg::new(0, size))));
                    let (qop, mop) = if insn.kind == InsnKind::Div {
                        (BinOp::UDiv, BinOp::UMod)
                    } else {
                        (BinOp::SDiv, BinOp::SMod)
                    };
                    lf.emit(Stmt::Set(
                        Reg::new(0, size),
                        Expr::bin(qop, Expr::var(ta), src.clone(), size),
                    ));
                    lf.emit(Stmt::Set(
                        Reg::new(2, size),
                        Expr::bin(mop, Expr::var(ta), src, size),
                    ));
                }
                None => {
                    lf.emit(Stmt::Raw(insn.to_string()));
                }
            }
            None
        }
        InsnKind::Shl | InsnKind::Shr | InsnKind::Sar | InsnKind::Rol | InsnKind::Ror => {
            if !matches!(&insn.ops[0], Operand::Reg(_)) {
                lf.emit(Stmt::Raw(insn.to_string()));
                return None;
            }
            let dst = match &insn.ops[0] {
                Operand::Reg(r) => *r,
                _ => Reg::new(0, 8),
            };
            let size = dst.size;
            let bits = size as i64 * 8;
            let cnt = read_operand(&insn.ops[1], next, 8);
            let op = match insn.kind {
                InsnKind::Shl => BinOp::Shl,
                InsnKind::Shr => BinOp::Shr,
                InsnKind::Sar => BinOp::Sar,
                InsnKind::Rol => BinOp::Rol,
                _ => BinOp::Ror,
            };
            let is_rot = op == BinOp::Rol || op == BinOp::Ror;
            let cnt_masked = Expr::bin(
                BinOp::And,
                cnt,
                Expr::imm(if is_rot { bits - 1 } else { 63 }, 8),
                8,
            );
            let r = Expr::bin(op, Expr::var(dst), cnt_masked.clone(), size);
            match lf.temp(size) {
                Some(tr) => {
                    lf.emit(Stmt::Set(tr, r.clone()));
                    let cfe = if is_rot {
                        if op == BinOp::Rol {
                            Expr::cond(
                                Cond::E,
                                Expr::bin(BinOp::And, Expr::var(tr), Expr::imm(1, size), size),
                                Expr::imm(1, size),
                            )
                        } else {
                            Expr::cond(
                                Cond::E,
                                Expr::bin(
                                    BinOp::Shr,
                                    Expr::var(tr),
                                    Expr::imm(bits - 1, size),
                                    size,
                                ),
                                Expr::imm(1, size),
                            )
                        }
                    } else {
                        let back_op = match op {
                            BinOp::Shl => BinOp::Shr,
                            _ => BinOp::Shl,
                        };
                        let back = Expr::bin(BinOp::Shr, Expr::imm(bits, size), cnt_masked, size);
                        let extracted = Expr::bin(
                            back_op,
                            Expr::var(dst),
                            Expr::bin(BinOp::Sub, back, Expr::imm(1, size), size),
                            size,
                        );
                        Expr::cond(
                            Cond::E,
                            Expr::bin(BinOp::And, extracted, Expr::imm(1, size), size),
                            Expr::imm(1, size),
                        )
                    };
                    lf.emit(Stmt::Set(flag_reg(FLAG_CF), cfe));
                    let ctx = FlagCtx::Shift { r: Expr::var(tr) };
                    let zsf = flag_defs(&ctx);
                    for d in zsf.into_iter().skip(1) {
                        lf.emit(d);
                    }
                    write_target(lf, &insn.ops[0], next, Expr::var(tr));
                    Some(ctx)
                }
                None => {
                    write_target(lf, &insn.ops[0], next, r);
                    None
                }
            }
        }
        InsnKind::Shld | InsnKind::Shrd => {
            lf.emit(Stmt::Raw(insn.to_string()));
            None
        }
        InsnKind::Setcc(c) => {
            let dst = match &insn.ops[0] {
                Operand::Reg(r) => *r,
                _ => Reg::new(0, 1),
            };
            lf.emit(Stmt::Set(dst, flag_read(*c)));
            None
        }
        InsnKind::Cmov(c) => {
            let dst = match &insn.ops[0] {
                Operand::Reg(r) => *r,
                _ => Reg::new(0, 8),
            };
            let src = read_operand(&insn.ops[1], next, dst.size);
            lf.emit(Stmt::Cmov(flag_read(*c), dst, src));
            None
        }
        InsnKind::Bt | InsnKind::Bts | InsnKind::Btr | InsnKind::Btc => {
            let size = insn.ops[0].size().max(1);
            let bits = size * 8;
            let base = read_operand(&insn.ops[0], next, size);
            let idx = read_operand(&insn.ops[1], next, size);
            let idx_m = match &insn.ops[1] {
                Operand::Imm(v) => Expr::imm(v & (bits as i64 - 1), size),
                _ => Expr::bin(BinOp::And, idx, Expr::imm(bits as i64 - 1, size), size),
            };
            let cfe = Expr::cond(
                Cond::E,
                Expr::bin(
                    BinOp::And,
                    Expr::bin(BinOp::Shr, base.clone(), idx_m.clone(), size),
                    Expr::imm(1, size),
                    size,
                ),
                Expr::imm(1, size),
            );
            lf.emit(Stmt::Set(flag_reg(FLAG_CF), cfe));
            let mask = Expr::bin(BinOp::Shl, Expr::imm(1, size), idx_m, size);
            match insn.kind {
                InsnKind::Bts => {
                    let r = Expr::bin(BinOp::Or, base, mask, size);
                    write_target(lf, &insn.ops[0], next, r);
                }
                InsnKind::Btr => {
                    let r = Expr::bin(BinOp::And, base, Expr::un(UnOp::Not, mask, size), size);
                    write_target(lf, &insn.ops[0], next, r);
                }
                InsnKind::Btc => {
                    let r = Expr::bin(BinOp::Xor, base, mask, size);
                    write_target(lf, &insn.ops[0], next, r);
                }
                _ => {}
            }
            None
        }
        InsnKind::Bswap => {
            let dst = match &insn.ops[0] {
                Operand::Reg(r) => *r,
                _ => Reg::new(0, 8),
            };
            let r = Expr::un(UnOp::Bswap, Expr::var(dst), dst.size);
            lf.emit(Stmt::Set(dst, r));
            None
        }
        InsnKind::Xadd => {
            let dst = match &insn.ops[0] {
                Operand::Reg(r) => *r,
                _ => Reg::new(0, 8),
            };
            let size = dst.size;
            let a = read_operand(&insn.ops[0], next, size);
            let b = read_operand(&insn.ops[1], next, size);
            match (lf.temp(size), lf.temp(size), lf.temp(size)) {
                (Some(ta), Some(tb), Some(tr)) => {
                    lf.emit(Stmt::Set(ta, a));
                    lf.emit(Stmt::Set(tb, b));
                    let r = Expr::bin(BinOp::Add, Expr::var(ta), Expr::var(tb), size);
                    lf.emit(Stmt::Set(tr, r.clone()));
                    let ctx = FlagCtx::Arith {
                        r: Expr::var(tr),
                        a: Expr::var(ta),
                        b: Expr::var(tb),
                        s: size,
                        add: true,
                    };
                    for d in flag_defs(&ctx) {
                        lf.emit(d);
                    }
                    write_target(lf, &insn.ops[1], next, Expr::var(ta));
                    write_target(lf, &insn.ops[0], next, Expr::var(tr));
                    Some(ctx)
                }
                _ => {
                    lf.emit(Stmt::Raw(insn.to_string()));
                    None
                }
            }
        }
        InsnKind::Cdqe => {
            lf.emit(Stmt::Set(
                Reg::new(0, 8),
                Expr::cast(Expr::var(Reg::new(0, 4)), 4, 8, true),
            ));
            None
        }
        InsnKind::Cwde => {
            lf.emit(Stmt::Set(
                Reg::new(0, 4),
                Expr::cast(Expr::var(Reg::new(0, 2)), 2, 4, true),
            ));
            None
        }
        InsnKind::Cdq => {
            lf.emit(Stmt::Set(
                Reg::new(2, 4),
                Expr::cast(
                    Expr::bin(
                        BinOp::Sar,
                        Expr::cast(Expr::var(Reg::new(0, 4)), 4, 8, true),
                        Expr::imm(32, 8),
                        8,
                    ),
                    8,
                    4,
                    false,
                ),
            ));
            None
        }
        InsnKind::Cqo => {
            lf.emit(Stmt::Set(
                Reg::new(2, 8),
                Expr::bin(BinOp::Sar, Expr::var(Reg::new(0, 8)), Expr::imm(63, 8), 8),
            ));
            None
        }
        InsnKind::Leave => {
            let rsp = Reg::new(4, 8);
            let rbp = Reg::new(5, 8);
            lf.emit(Stmt::Set(
                rsp,
                Expr::bin(BinOp::Add, Expr::var(rbp), Expr::imm(8, 8), 8),
            ));
            lf.emit(Stmt::Set(rbp, Expr::Load(Box::new(Expr::var(rbp)), 8)));
            None
        }
        InsnKind::Clc => {
            lf.emit(Stmt::Set(flag_reg(FLAG_CF), Expr::imm(0, 1)));
            None
        }
        InsnKind::Stc => {
            lf.emit(Stmt::Set(flag_reg(FLAG_CF), Expr::imm(1, 1)));
            None
        }
        InsnKind::Call => match insn.ops.first() {
            Some(Operand::Imm(t)) => {
                lf.emit(Stmt::Call(Some(*t as u64), None));
                None
            }
            _ => {
                lf.emit(Stmt::Call(None, Some(insn.to_string())));
                None
            }
        },
        InsnKind::Nop | InsnKind::Endbr | InsnKind::Fence => {
            lf.emit(Stmt::Nop);
            None
        }
        _ => {
            lf.emit(Stmt::Raw(insn.to_string()));
            None
        }
    }
}

pub fn lift_block(block: &Block, sys_term: bool) -> IRBlock {
    let mut lf = Lifter {
        out: Vec::new(),
        temp_count: 0,
    };
    let mut ctx: Option<FlagCtx> = None;
    let mut snap_tmp: Option<Reg> = None;
    if !block.switch_targets.is_empty() {
        if let Some((slot, snap_at)) = block.switch_snap {
            if snap_at.is_none() {
                if let Some(t) = lf.temp(8) {
                    lf.emit(Stmt::Set(t, Expr::var(Reg::new(slot, 8))));
                    snap_tmp = Some(t);
                }
            }
        }
    }
    for insn in &block.insns {
        match &insn.kind {
            InsnKind::Jcc(c) => {
                let target = match insn.direct_target() {
                    Some(t) => t,
                    None => {
                        lf.emit(Stmt::Raw(insn.to_string()));
                        continue;
                    }
                };
                let cond = ctx
                    .as_ref()
                    .and_then(|fc| refine(fc, *c))
                    .unwrap_or_else(|| flag_read(*c));
                return IRBlock {
                    addr: block.addr,
                    stmts: lf.out,
                    term: Term::Branch(cond, target, insn.end()),
                };
            }
            InsnKind::Loop | InsnKind::Loope | InsnKind::Loopne | InsnKind::Jrcxz => {
                let target = match insn.direct_target() {
                    Some(t) => t,
                    None => {
                        lf.emit(Stmt::Raw(insn.to_string()));
                        continue;
                    }
                };
                let ecx = Expr::var(Reg::new(1, 8));
                let cond = match insn.kind {
                    InsnKind::Jrcxz => Expr::cond(Cond::E, ecx, Expr::imm(0, 8)),
                    InsnKind::Loop => Expr::cond(Cond::Ne, ecx, Expr::imm(0, 8)),
                    InsnKind::Loope => bool_and(
                        Expr::cond(Cond::Ne, ecx, Expr::imm(0, 8)),
                        flag_read(Cond::E),
                    ),
                    _ => bool_and(
                        Expr::cond(Cond::Ne, ecx, Expr::imm(0, 8)),
                        flag_read(Cond::Ne),
                    ),
                };
                return IRBlock {
                    addr: block.addr,
                    stmts: lf.out,
                    term: Term::Branch(cond, target, insn.end()),
                };
            }
            InsnKind::Jmp => {
                if let Some(Operand::Imm(t)) = insn.ops.first() {
                    return IRBlock {
                        addr: block.addr,
                        stmts: lf.out,
                        term: Term::Goto(*t as u64),
                    };
                }
                if !block.switch_targets.is_empty() {
                    if let Some((slot, _)) = block.switch_snap {
                        let idx = match snap_tmp {
                            Some(t) => Expr::var(t),
                            None => Expr::var(Reg::new(slot, 8)),
                        };
                        let cases = block
                            .switch_targets
                            .iter()
                            .enumerate()
                            .map(|(i, t)| (i as i64, *t))
                            .collect();
                        return IRBlock {
                            addr: block.addr,
                            stmts: lf.out,
                            term: Term::Switch(idx, cases, None),
                        };
                    }
                }
                return IRBlock {
                    addr: block.addr,
                    stmts: lf.out,
                    term: Term::Stop,
                };
            }
            InsnKind::Ret | InsnKind::RetImm => {
                let val = Expr::var(Reg::new(0, 8));
                return IRBlock {
                    addr: block.addr,
                    stmts: lf.out,
                    term: Term::Ret(Some(val)),
                };
            }
            InsnKind::Bad | InsnKind::Ud2 | InsnKind::Int3 => {
                lf.emit(Stmt::Raw(insn.to_string()));
                return IRBlock {
                    addr: block.addr,
                    stmts: lf.out,
                    term: Term::Stop,
                };
            }
            InsnKind::Syscall if sys_term => {
                lf.emit(Stmt::Raw(insn.to_string()));
                return IRBlock {
                    addr: block.addr,
                    stmts: lf.out,
                    term: Term::Stop,
                };
            }
            _ => {}
        }
        ctx = lift_insn(&mut lf, insn, insn.end());
        if snap_tmp.is_none() {
            if let Some((slot, Some(sa))) = block.switch_snap {
                if insn.addr == sa {
                    if let Some(t) = lf.temp(8) {
                        lf.emit(Stmt::Set(t, Expr::var(Reg::new(slot, 8))));
                        snap_tmp = Some(t);
                    }
                }
            }
        }
    }
    let fall = block.insns.last().map(|i| i.end()).unwrap_or(block.addr);
    IRBlock {
        addr: block.addr,
        stmts: lf.out,
        term: Term::Fall(fall),
    }
}

pub fn lift_function(f: &Function) -> IRFunction {
    let mut blocks = std::collections::BTreeMap::new();
    for (addr, b) in &f.blocks {
        blocks.insert(*addr, lift_block(b, f.syscall_terminal));
    }
    IRFunction {
        addr: f.addr,
        name: f.name.clone(),
        blocks,
        has_indirect: f.has_indirect,
        has_ret: true,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::analysis::explore;
    use crate::core::Cond;
    use crate::loader::raw;

    fn lift_code(code: &[u8], base: u64) -> IRFunction {
        let bin = raw::parse(code, base).unwrap();
        let prog = explore(&bin);
        lift_function(&prog.funcs[0])
    }

    #[test]
    fn syscall_terminal_mode() {
        let base = 0x20000u64;
        let code = [
            0xb8, 0x01, 0x00, 0x00, 0x00, 0x0f, 0x05, 0xb8, 0x3c, 0x00, 0x00, 0x00, 0x0f, 0x05,
            0xc3,
        ];
        let bin = raw::parse(&code, base).unwrap();
        let prog = crate::analysis::explore_with(&bin, true);
        let f = lift_function(&prog.funcs[0]);
        assert_eq!(f.blocks.len(), 1);
        let b = f.block(base).unwrap();
        assert!(matches!(b.term, Term::Stop));
        assert!(b
            .stmts
            .iter()
            .any(|s| matches!(s, Stmt::Raw(r) if r.contains("syscall"))));
        assert!(prog.syscall_terminal);
        let prog2 = crate::analysis::explore(&bin);
        let f2 = lift_function(&prog2.funcs[0]);
        let b2 = f2.block(base).unwrap();
        assert!(
            matches!(b2.term, Term::Ret(_)),
            "term={:?} blocks={} flag={}",
            b2.term,
            f2.blocks.len(),
            prog2.syscall_terminal
        );
        assert!(!prog2.syscall_terminal);
    }

    #[test]
    fn sse_copies_lift_as_opaque_vectors() {
        let base = 0x20000u64;
        let code = [
            0xf3, 0x0f, 0x10, 0x45, 0xf8, 0x0f, 0x28, 0xd0, 0x0f, 0x29, 0x45, 0xe8, 0xc3,
        ];
        let f = lift_code(&code, base);
        let b = f.block(base).unwrap();
        let xmm0 = Reg::new(crate::core::XMM_BASE, 16);
        let xmm2 = Reg::new(crate::core::XMM_BASE + 2, 16);
        assert!(b
            .stmts
            .iter()
            .any(|s| matches!(s, Stmt::Set(r, Expr::Load(_, 4)) if *r == xmm0)));
        assert!(b
            .stmts
            .iter()
            .any(|s| matches!(s, Stmt::Set(r, Expr::Var(v)) if *r == xmm2 && *v == xmm0)));
        assert!(b.stmts.iter().any(|s| matches!(
            s,
            Stmt::Store(_, 16, Expr::Var(v))
                if v.slot >= crate::core::XMM_BASE
        )));
        assert!(
            !b.stmts.iter().any(|s| matches!(s, Stmt::Raw(_))),
            "copy sequences must not fall back to Raw"
        );
    }

    #[test]
    fn cmp_je_refines_to_condition() {
        let base = 0x1000u64;
        let code = [0x83, 0xf8, 0x05, 0x74, 0x02, 0x31, 0xc0, 0xc3];
        let f = lift_code(&code, base);
        let b = f.block(base).unwrap();
        match &b.term {
            Term::Branch(cond, t, fall) => {
                assert_eq!(*t, base + 7);
                assert_eq!(*fall, base + 5);
                match cond {
                    Expr::Cond { c, a, b: bb } => {
                        assert_eq!(*c, Cond::E);
                        assert_eq!(**a, Expr::var(Reg::new(0, 4)));
                        assert_eq!(**bb, Expr::imm(5, 4));
                    }
                    other => panic!("expected refined cond, got {other:?}"),
                }
            }
            other => panic!("expected branch, got {other:?}"),
        }
    }

    #[test]
    fn test_je_refines_to_zero_check() {
        let base = 0x2000u64;
        let code = [0x85, 0xc0, 0x74, 0x01, 0x90, 0xc3];
        let f = lift_code(&code, base);
        let b = f.block(base).unwrap();
        match &b.term {
            Term::Branch(cond, t, _) => {
                assert_eq!(*t, base + 5);
                match cond {
                    Expr::Cond { c, a, b: bb } => {
                        assert_eq!(*c, Cond::E);
                        assert!(matches!(**a, Expr::Var(r) if r.slot >= 40));
                        assert_eq!(**bb, Expr::imm(0, 4));
                    }
                    other => panic!("expected refined cond, got {other:?}"),
                }
            }
            other => panic!("expected branch, got {other:?}"),
        }
    }

    #[test]
    fn add_uses_temp_and_refines() {
        let base = 0x3000u64;
        let code = [0x83, 0xc0, 0x05, 0x7c, 0x01, 0x90, 0xc3];
        let f = lift_code(&code, base);
        let b = f.block(base).unwrap();
        let mut found_temp = false;
        for s in &b.stmts {
            if let Stmt::Set(r, _) = s {
                if r.slot >= 40 {
                    found_temp = true;
                }
            }
        }
        assert!(found_temp);
        match &b.term {
            Term::Branch(Expr::Cond { c, a, b: rhs }, _, _) => {
                assert_eq!(*c, Cond::L);
                assert!(matches!(**a, Expr::Bin(BinOp::And, _, _, 4)));
                assert_eq!(**rhs, Expr::imm(sign_mask(4), 4));
            }
            other => panic!("expected refined jl, got {other:?}"),
        }
    }

    #[test]
    fn mov_imm_is_sized() {
        let base = 0x4000u64;
        let code = [0xb8, 0xff, 0xff, 0xff, 0xff, 0xc3];
        let f = lift_code(&code, base);
        let b = f.block(base).unwrap();
        match &b.stmts[0] {
            Stmt::Set(r, val) => {
                assert_eq!(*r, Reg::new(0, 4));
                assert_eq!(*val, Expr::imm(0xffff_ffff, 4));
            }
            other => panic!("expected set, got {other:?}"),
        }
    }

    #[test]
    fn push_pop_sequence() {
        let base = 0x5000u64;
        let code = [0x55, 0x48, 0x89, 0xe5, 0x5d, 0xc3];
        let f = lift_code(&code, base);
        let b = f.block(base).unwrap();
        let mut texts = Vec::new();
        for s in &b.stmts {
            texts.push(format!("{s:?}"));
        }
        let joined = texts.join("\n");
        assert!(joined.contains("Store"));
        assert!(joined.contains("Sub"));
        assert!(joined.contains("Add"));
    }

    #[test]
    fn rip_relative_resolves_to_imm() {
        let base = 0x6000u64;
        let code = [0x48, 0x8b, 0x05, 0x07, 0x00, 0x00, 0x00, 0xc3];
        let f = lift_code(&code, base);
        let b = f.block(base).unwrap();
        match &b.stmts[0] {
            Stmt::Set(_, Expr::Load(addr, _)) => {
                assert_eq!(**addr, Expr::imm(0x600e, 8));
            }
            other => panic!("expected load with imm addr, got {other:?}"),
        }
    }

    #[test]
    fn ret_terminates_with_rax() {
        let base = 0x7000u64;
        let code = [0x31, 0xc0, 0xc3];
        let f = lift_code(&code, base);
        let b = f.block(base).unwrap();
        match &b.term {
            Term::Ret(Some(Expr::Var(r))) => assert_eq!(r.slot, 0),
            other => panic!("expected ret, got {other:?}"),
        }
    }

    #[test]
    fn xor_self_becomes_logic_ctx() {
        let base = 0x8000u64;
        let code = [0x31, 0xc0, 0x74, 0x01, 0x90, 0xc3];
        let f = lift_code(&code, base);
        let b = f.block(base).unwrap();
        match &b.term {
            Term::Branch(Expr::Cond { c, a, b: rhs }, _, _) => {
                assert_eq!(*c, Cond::E);
                assert!(matches!(**a, Expr::Var(r) if r.slot >= 40));
                assert_eq!(**rhs, Expr::imm(0, 4));
            }
            other => panic!("expected cond on temp, got {other:?}"),
        }
    }
}
