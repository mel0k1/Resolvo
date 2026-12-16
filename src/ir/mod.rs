pub mod lift;

pub use lift::lift_function;

use crate::core::{Cond, Reg};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    UDiv,
    UMod,
    SDiv,
    SMod,
    And,
    Or,
    Xor,
    Shl,
    Shr,
    Sar,
    Rol,
    Ror,
}

impl BinOp {
    pub fn symbol(self) -> &'static str {
        match self {
            BinOp::Add => "+",
            BinOp::Sub => "-",
            BinOp::Mul => "*",
            BinOp::UDiv => "/",
            BinOp::UMod => "%",
            BinOp::SDiv => "/",
            BinOp::SMod => "%",
            BinOp::And => "&",
            BinOp::Or => "|",
            BinOp::Xor => "^",
            BinOp::Shl => "<<",
            BinOp::Shr => ">>",
            BinOp::Sar => ">>",
            BinOp::Rol => "rol",
            BinOp::Ror => "ror",
        }
    }

    pub fn is_commutative(self) -> bool {
        matches!(
            self,
            BinOp::Add | BinOp::Mul | BinOp::And | BinOp::Or | BinOp::Xor
        )
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum UnOp {
    Not,
    Neg,
    Bswap,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Expr {
    Imm(i64, u8),
    Var(Reg),
    Load(Box<Expr>, u8),
    Bin(BinOp, Box<Expr>, Box<Expr>, u8),
    Un(UnOp, Box<Expr>, u8),
    Cast {
        e: Box<Expr>,
        from: u8,
        to: u8,
        signed: bool,
    },
    Cond {
        c: Cond,
        a: Box<Expr>,
        b: Box<Expr>,
    },
}

impl Expr {
    pub fn size(&self) -> u8 {
        match self {
            Expr::Imm(_, s) => *s,
            Expr::Var(r) => r.size,
            Expr::Load(_, s) => *s,
            Expr::Bin(_, _, _, s) => *s,
            Expr::Un(_, _, s) => *s,
            Expr::Cast { to, .. } => *to,
            Expr::Cond { .. } => 1,
        }
    }

    pub fn imm(v: i64, s: u8) -> Expr {
        Expr::Imm(v, s)
    }

    pub fn var(r: Reg) -> Expr {
        Expr::Var(r)
    }

    pub fn bin(op: BinOp, a: Expr, b: Expr, s: u8) -> Expr {
        Expr::Bin(op, Box::new(a), Box::new(b), s)
    }

    pub fn un(op: UnOp, a: Expr, s: u8) -> Expr {
        Expr::Un(op, Box::new(a), s)
    }

    pub fn cast(e: Expr, from: u8, to: u8, signed: bool) -> Expr {
        Expr::Cast {
            e: Box::new(e),
            from,
            to,
            signed,
        }
    }

    pub fn cond(c: Cond, a: Expr, b: Expr) -> Expr {
        Expr::Cond {
            c,
            a: Box::new(a),
            b: Box::new(b),
        }
    }

    pub fn as_imm(&self) -> Option<i64> {
        match self {
            Expr::Imm(v, _) => Some(*v),
            _ => None,
        }
    }

    pub fn wrap_if_cond(self, s: u8) -> Expr {
        if matches!(self, Expr::Cond { .. }) {
            Expr::cast(self, 1, s, false)
        } else {
            self
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Stmt {
    Set(Reg, Expr),
    Store(Expr, u8, Expr),
    Call(Option<u64>, Option<String>),
    Cmov(Expr, Reg, Expr),
    Op(Reg, String),
    Raw(String),
    Nop,
}

#[derive(Clone, Debug)]
pub enum Term {
    Branch(Expr, u64, u64),
    Goto(u64),
    Switch(Expr, Vec<(i64, u64)>, Option<u64>),
    Ret(Option<Expr>),
    Stop,
    Fall(u64),
}

#[derive(Clone, Debug)]
pub struct IRBlock {
    pub addr: u64,
    pub stmts: Vec<Stmt>,
    pub term: Term,
}

#[derive(Clone, Debug)]
pub struct IRFunction {
    pub addr: u64,
    pub name: Option<String>,
    pub blocks: BTreeMapIR,
    pub has_indirect: bool,
    pub has_ret: bool,
}

pub type BTreeMapIR = std::collections::BTreeMap<u64, IRBlock>;

impl IRFunction {
    pub fn block(&self, addr: u64) -> Option<&IRBlock> {
        self.blocks.get(&addr)
    }
}

pub const FLAG_CF: u8 = crate::core::FLAG_CF;
pub const FLAG_ZF: u8 = crate::core::FLAG_ZF;
pub const FLAG_SF: u8 = crate::core::FLAG_SF;
pub const FLAG_OF: u8 = crate::core::FLAG_OF;
pub const FLAG_PF: u8 = crate::core::FLAG_PF;

pub fn flag_reg(id: u8) -> Reg {
    Reg::flag(id)
}

fn size_bits(size: u8) -> u32 {
    let bits = (size as u32).clamp(1, 8) * 8;
    bits - 1
}

pub fn sign_mask(size: u8) -> i64 {
    1i64 << size_bits(size)
}

pub fn min_value(size: u8) -> i64 {
    (-1i64) << size_bits(size)
}

pub fn max_value(size: u8) -> i64 {
    (1i64 << size_bits(size)) - 1
}

pub fn umax_value(size: u8) -> i64 {
    mask_value(-1, size)
}

pub fn mask_value(v: i64, size: u8) -> i64 {
    match size {
        1 => v as i8 as i64 & 0xff,
        2 => v as i16 as i64 & 0xffff,
        4 => v as i32 as i64 & 0xffff_ffff,
        _ => v,
    }
}

pub fn simplify_neg(e: Expr) -> Expr {
    match e {
        Expr::Imm(v, s) => Expr::imm(if v != 0 { 0 } else { 1 }, s),
        Expr::Cond { c, a, b } => Expr::Cond {
            c: c.invert(),
            a,
            b,
        },
        other => Expr::un(UnOp::Not, other, 1),
    }
}
