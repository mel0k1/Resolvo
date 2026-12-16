use std::fmt;

pub const RIP_SLOT: u8 = 16;
pub const FLAG_BASE: u8 = 32;
pub const FLAG_CF: u8 = 32;
pub const FLAG_ZF: u8 = 33;
pub const FLAG_SF: u8 = 34;
pub const FLAG_OF: u8 = 35;
pub const FLAG_PF: u8 = 36;
pub const FLAG_AF: u8 = 37;
pub const XMM_BASE: u8 = 64;

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct Reg {
    pub slot: u8,
    pub size: u8,
    pub offset: u8,
}

impl Reg {
    pub fn new(slot: u8, size: u8) -> Reg {
        Reg {
            slot,
            size,
            offset: 0,
        }
    }

    pub fn high(slot: u8) -> Reg {
        Reg {
            slot,
            size: 1,
            offset: 1,
        }
    }

    pub fn rip() -> Reg {
        Reg {
            slot: RIP_SLOT,
            size: 8,
            offset: 0,
        }
    }

    pub fn flag(id: u8) -> Reg {
        Reg {
            slot: id,
            size: 1,
            offset: 0,
        }
    }

    pub fn is_flag(self) -> bool {
        self.slot >= FLAG_BASE && self.slot <= FLAG_AF
    }

    pub fn name(self) -> &'static str {
        reg_name(self.slot, self.size, self.offset)
    }
}

pub fn reg_name(slot: u8, size: u8, offset: u8) -> &'static str {
    const N64: [&str; 17] = [
        "rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12",
        "r13", "r14", "r15", "rip",
    ];
    const N32: [&str; 16] = [
        "eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi", "r8d", "r9d", "r10d", "r11d",
        "r12d", "r13d", "r14d", "r15d",
    ];
    const N16: [&str; 16] = [
        "ax", "cx", "dx", "bx", "sp", "bp", "si", "di", "r8w", "r9w", "r10w", "r11w", "r12w",
        "r13w", "r14w", "r15w",
    ];
    const N8L: [&str; 16] = [
        "al", "cl", "dl", "bl", "spl", "bpl", "sil", "dil", "r8b", "r9b", "r10b", "r11b", "r12b",
        "r13b", "r14b", "r15b",
    ];
    const N8H: [&str; 4] = ["ah", "ch", "dh", "bh"];
    const NF: [&str; 6] = ["cf", "zf", "sf", "of", "pf", "af"];
    const NT: [&str; 16] = [
        "t0", "t1", "t2", "t3", "t4", "t5", "t6", "t7", "t8", "t9", "t10", "t11", "t12", "t13",
        "t14", "t15",
    ];
    if slot >= XMM_BASE {
        const NX: [&str; 16] = [
            "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7", "xmm8", "xmm9",
            "xmm10", "xmm11", "xmm12", "xmm13", "xmm14", "xmm15",
        ];
        const NY: [&str; 16] = [
            "ymm0", "ymm1", "ymm2", "ymm3", "ymm4", "ymm5", "ymm6", "ymm7", "ymm8", "ymm9",
            "ymm10", "ymm11", "ymm12", "ymm13", "ymm14", "ymm15",
        ];
        if size == 32 {
            return NY[(slot - XMM_BASE) as usize];
        }
        return NX[(slot - XMM_BASE) as usize];
    }
    if slot >= 40 {
        return NT[(slot - 40) as usize];
    }
    if slot >= FLAG_BASE {
        return NF[(slot - FLAG_BASE) as usize];
    }
    if slot == RIP_SLOT {
        return "rip";
    }
    match size {
        8 => N64[slot as usize],
        4 => N32[slot as usize],
        2 => N16[slot as usize],
        1 => {
            if offset == 1 && slot < 4 {
                N8H[slot as usize]
            } else {
                N8L[slot as usize]
            }
        }
        _ => "?",
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Cond {
    O,
    No,
    B,
    Ae,
    E,
    Ne,
    Be,
    A,
    S,
    Ns,
    P,
    Np,
    L,
    Ge,
    Le,
    G,
}

impl Cond {
    pub fn code(self) -> u8 {
        match self {
            Cond::O => 0,
            Cond::No => 1,
            Cond::B => 2,
            Cond::Ae => 3,
            Cond::E => 4,
            Cond::Ne => 5,
            Cond::Be => 6,
            Cond::A => 7,
            Cond::S => 8,
            Cond::Ns => 9,
            Cond::P => 10,
            Cond::Np => 11,
            Cond::L => 12,
            Cond::Ge => 13,
            Cond::Le => 14,
            Cond::G => 15,
        }
    }

    pub fn from_code(c: u8) -> Cond {
        match c & 0xF {
            0 => Cond::O,
            1 => Cond::No,
            2 => Cond::B,
            3 => Cond::Ae,
            4 => Cond::E,
            5 => Cond::Ne,
            6 => Cond::Be,
            7 => Cond::A,
            8 => Cond::S,
            9 => Cond::Ns,
            10 => Cond::P,
            11 => Cond::Np,
            12 => Cond::L,
            13 => Cond::Ge,
            14 => Cond::Le,
            _ => Cond::G,
        }
    }

    pub fn suffix(self) -> &'static str {
        [
            "o", "no", "b", "ae", "e", "ne", "be", "a", "s", "ns", "p", "np", "l", "ge", "le", "g",
        ][self.code() as usize]
    }

    pub fn invert(self) -> Cond {
        Cond::from_code(self.code() ^ 1)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MemOperand {
    pub base: Option<Reg>,
    pub index: Option<Reg>,
    pub scale: u8,
    pub disp: i64,
    pub size: u8,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Operand {
    Reg(Reg),
    Imm(i64),
    Mem(MemOperand),
}

impl Operand {
    pub fn size(&self) -> u8 {
        match self {
            Operand::Reg(r) => r.size,
            Operand::Imm(_) => 0,
            Operand::Mem(m) => m.size,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InsnKind {
    Bad,
    Nop,
    Endbr,
    Ud2,
    Int3,
    Syscall,
    Cpuid,
    Rdtsc,
    Fence,
    Clc,
    Stc,
    Mov,
    Movzx,
    Movsx,
    Movsxd,
    Lea,
    Xchg,
    Xadd,
    Push,
    Pop,
    Pushf,
    Popf,
    Add,
    Adc,
    Sub,
    Sbb,
    And,
    Or,
    Xor,
    Cmp,
    Test,
    Not,
    Neg,
    Mul,
    Imul,
    Div,
    Idiv,
    Inc,
    Dec,
    Shl,
    Shr,
    Sar,
    Rol,
    Ror,
    Shld,
    Shrd,
    Jmp,
    Jcc(Cond),
    Loop,
    Loope,
    Loopne,
    Jrcxz,
    Call,
    Ret,
    RetImm,
    Leave,
    Setcc(Cond),
    Cmov(Cond),
    Bt,
    Bts,
    Btr,
    Btc,
    Bswap,
    Movs,
    Stos,
    Lods,
    Cmps,
    Scas,
    Cdqe,
    Cwde,
    Cdq,
    Cqo,
    Movss,
    Movsd,
    Movaps,
    Movapd,
    Movups,
    Movupd,
    Xorps,
    Pxor,
    Vxorps,
    Vpxor,
    VMovss,
    VMovsd,
    VMovaps,
    VMovapd,
    VMovups,
    VMovupd,
    Sse(String),
}

impl InsnKind {
    pub fn mnemonic(&self) -> String {
        match self {
            InsnKind::Bad => "(bad)".into(),
            InsnKind::Nop => "nop".into(),
            InsnKind::Endbr => "endbr64".into(),
            InsnKind::Ud2 => "ud2".into(),
            InsnKind::Int3 => "int3".into(),
            InsnKind::Syscall => "syscall".into(),
            InsnKind::Cpuid => "cpuid".into(),
            InsnKind::Rdtsc => "rdtsc".into(),
            InsnKind::Fence => "lfence".into(),
            InsnKind::Clc => "clc".into(),
            InsnKind::Stc => "stc".into(),
            InsnKind::Mov => "mov".into(),
            InsnKind::Movzx => "movzx".into(),
            InsnKind::Movsx => "movsx".into(),
            InsnKind::Movsxd => "movsxd".into(),
            InsnKind::Lea => "lea".into(),
            InsnKind::Xchg => "xchg".into(),
            InsnKind::Xadd => "xadd".into(),
            InsnKind::Push => "push".into(),
            InsnKind::Pop => "pop".into(),
            InsnKind::Pushf => "pushf".into(),
            InsnKind::Popf => "popf".into(),
            InsnKind::Add => "add".into(),
            InsnKind::Adc => "adc".into(),
            InsnKind::Sub => "sub".into(),
            InsnKind::Sbb => "sbb".into(),
            InsnKind::And => "and".into(),
            InsnKind::Or => "or".into(),
            InsnKind::Xor => "xor".into(),
            InsnKind::Cmp => "cmp".into(),
            InsnKind::Test => "test".into(),
            InsnKind::Not => "not".into(),
            InsnKind::Neg => "neg".into(),
            InsnKind::Mul => "mul".into(),
            InsnKind::Imul => "imul".into(),
            InsnKind::Div => "div".into(),
            InsnKind::Idiv => "idiv".into(),
            InsnKind::Inc => "inc".into(),
            InsnKind::Dec => "dec".into(),
            InsnKind::Shl => "shl".into(),
            InsnKind::Shr => "shr".into(),
            InsnKind::Sar => "sar".into(),
            InsnKind::Rol => "rol".into(),
            InsnKind::Ror => "ror".into(),
            InsnKind::Shld => "shld".into(),
            InsnKind::Shrd => "shrd".into(),
            InsnKind::Jmp => "jmp".into(),
            InsnKind::Jcc(c) => format!("j{}", c.suffix()),
            InsnKind::Loop => "loop".into(),
            InsnKind::Loope => "loope".into(),
            InsnKind::Loopne => "loopne".into(),
            InsnKind::Jrcxz => "jrcxz".into(),
            InsnKind::Call => "call".into(),
            InsnKind::Ret => "ret".into(),
            InsnKind::RetImm => "ret".into(),
            InsnKind::Leave => "leave".into(),
            InsnKind::Setcc(c) => format!("set{}", c.suffix()),
            InsnKind::Cmov(c) => format!("cmov{}", c.suffix()),
            InsnKind::Bt => "bt".into(),
            InsnKind::Bts => "bts".into(),
            InsnKind::Btr => "btr".into(),
            InsnKind::Btc => "btc".into(),
            InsnKind::Bswap => "bswap".into(),
            InsnKind::Movs => "movs".into(),
            InsnKind::Stos => "stos".into(),
            InsnKind::Lods => "lods".into(),
            InsnKind::Cmps => "cmps".into(),
            InsnKind::Scas => "scas".into(),
            InsnKind::Cdqe => "cdqe".into(),
            InsnKind::Cwde => "cwde".into(),
            InsnKind::Cdq => "cdq".into(),
            InsnKind::Cqo => "cqo".into(),
            InsnKind::Movss => "movss".into(),
            InsnKind::Movsd => "movsd".into(),
            InsnKind::Movaps => "movaps".into(),
            InsnKind::Movapd => "movapd".into(),
            InsnKind::Movups => "movups".into(),
            InsnKind::Movupd => "movupd".into(),
            InsnKind::Xorps => "xorps".into(),
            InsnKind::Pxor => "pxor".into(),
            InsnKind::Vxorps => "vxorps".into(),
            InsnKind::Vpxor => "vpxor".into(),
            InsnKind::VMovss => "vmovss".into(),
            InsnKind::VMovsd => "vmovsd".into(),
            InsnKind::VMovaps => "vmovaps".into(),
            InsnKind::VMovapd => "vmovapd".into(),
            InsnKind::VMovups => "vmovups".into(),
            InsnKind::VMovupd => "vmovupd".into(),
            InsnKind::Sse(m) => m.clone(),
        }
    }
}

#[derive(Clone, Debug)]
pub struct Insn {
    pub addr: u64,
    pub len: u32,
    pub kind: InsnKind,
    pub ops: Vec<Operand>,
    pub rep: bool,
    pub repne: bool,
}

impl Insn {
    pub fn end(&self) -> u64 {
        self.addr + self.len as u64
    }

    pub fn direct_target(&self) -> Option<u64> {
        match &self.kind {
            InsnKind::Jmp
            | InsnKind::Call
            | InsnKind::Jcc(_)
            | InsnKind::Loop
            | InsnKind::Loope
            | InsnKind::Loopne
            | InsnKind::Jrcxz => match self.ops.first() {
                Some(Operand::Imm(t)) => Some(*t as u64),
                _ => None,
            },
            _ => None,
        }
    }

    pub fn is_unconditional_stop(&self) -> bool {
        matches!(
            self.kind,
            InsnKind::Jmp | InsnKind::Ret | InsnKind::RetImm | InsnKind::Ud2 | InsnKind::Int3
        )
    }

    pub fn is_conditional(&self) -> bool {
        matches!(
            self.kind,
            InsnKind::Jcc(_)
                | InsnKind::Loop
                | InsnKind::Loope
                | InsnKind::Loopne
                | InsnKind::Jrcxz
        )
    }
}

pub fn size_word(size: u8) -> &'static str {
    match size {
        1 => "byte",
        2 => "word",
        4 => "dword",
        8 => "qword",
        16 => "xmmword",
        _ => "",
    }
}

pub fn size_prefix(size: u8) -> &'static str {
    match size {
        1 => "byte ptr",
        2 => "word ptr",
        4 => "dword ptr",
        8 => "qword ptr",
        16 => "xmmword ptr",
        _ => "",
    }
}

pub fn hex_i(v: i64) -> String {
    if v < 0 {
        format!("-0x{:x}", (v as i128).unsigned_abs())
    } else {
        format!("0x{:x}", v)
    }
}

impl fmt::Display for MemOperand {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut parts: Vec<String> = Vec::new();
        if let Some(b) = self.base {
            parts.push(b.name().to_string());
        }
        if let Some(i) = self.index {
            if self.scale == 1 {
                parts.push(i.name().to_string());
            } else {
                parts.push(format!("{}*{}", i.name(), self.scale));
            }
        }
        if self.disp != 0 || parts.is_empty() || self.base == Some(Reg::rip()) {
            parts.push(hex_i(self.disp));
        }
        let body = parts.join(" + ").replace(" + -", " - ");
        write!(f, "[{body}]")
    }
}

impl fmt::Display for Operand {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Operand::Reg(r) => write!(f, "{}", r.name()),
            Operand::Imm(v) => write!(f, "{}", hex_i(*v)),
            Operand::Mem(m) => write!(f, "{} {}", size_prefix(m.size), m),
        }
    }
}

impl fmt::Display for Insn {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut m = self.kind.mnemonic();
        if self.repne {
            m = format!("repne {}", m);
        } else if self.rep {
            m = format!("rep {}", m);
        }
        let ops = if matches!(
            self.kind,
            InsnKind::Movs | InsnKind::Stos | InsnKind::Lods | InsnKind::Cmps | InsnKind::Scas
        ) {
            match self.ops.first() {
                Some(Operand::Imm(sz)) => vec![format!("{} ptr 0x{}", size_word(*sz as u8), sz)],
                _ => self.ops.iter().map(|o| o.to_string()).collect::<Vec<_>>(),
            }
        } else {
            self.ops.iter().map(|o| o.to_string()).collect::<Vec<_>>()
        };
        let opstr = ops.join(", ");
        if opstr.is_empty() {
            write!(f, "{m}")
        } else {
            write!(f, "{m} {opstr}")
        }
    }
}

pub fn insn_bytes_hex(data: &[u8]) -> String {
    data.iter()
        .map(|b| format!("{:02x}", b))
        .collect::<Vec<_>>()
        .join(" ")
}
