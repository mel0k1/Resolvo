use crate::core::{reg_name, Cond, Reg};
use crate::decomp::ext::{self, CType};
use crate::decomp::structs::{self, FrameInfo};
use crate::decomp::types::{Sig, ABI_SLOTS};
use crate::ir::*;
use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap, HashSet};

pub struct CallCtx {
    pub sigs: HashMap<u64, Sig>,
    pub strings: HashMap<u64, String>,
}

pub struct CallSig {
    pub ret: Option<String>,
    pub args: Vec<String>,
    pub slots: Vec<u8>,
    pub varargs: bool,
}

struct RenderCtx {
    frame: Option<FrameInfo>,
    sigs: HashMap<u64, Sig>,
    strings: HashMap<u64, String>,
}

thread_local! {
    static RENDER: RefCell<RenderCtx> = RefCell::new(RenderCtx {
        frame: None,
        sigs: HashMap::new(),
        strings: HashMap::new(),
    });
}

fn c_escape(s: &str) -> String {
    let mut out = String::new();
    for c in s.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            _ => out.push(c),
        }
    }
    out
}

pub fn string_literal_at(v: i64) -> Option<String> {
    let addr = u64::try_from(v).ok()?;
    RENDER.with(|rc| {
        rc.borrow()
            .strings
            .get(&addr)
            .map(|s| format!("\"{}\"", c_escape(s)))
    })
}

pub fn with_sigs<T>(sigs: &HashMap<u64, Sig>, f: impl FnOnce() -> T) -> T {
    RENDER.with(|rc| rc.borrow_mut().sigs = sigs.clone());
    let out = f();
    RENDER.with(|rc| rc.borrow_mut().sigs = HashMap::new());
    out
}

pub fn with_strings<T>(strings: &HashMap<u64, String>, f: impl FnOnce() -> T) -> T {
    RENDER.with(|rc| rc.borrow_mut().strings = strings.clone());
    let out = f();
    RENDER.with(|rc| rc.borrow_mut().strings = HashMap::new());
    out
}

pub fn call_info(names: &HashMap<u64, String>, t: u64) -> Option<(String, CallSig)> {
    let name = names.get(&t).cloned()?;
    if let Some(ext) = ext::lookup(&name) {
        return Some((
            name,
            CallSig {
                ret: if ext.ret == CType::Void {
                    None
                } else {
                    Some(ext.ret.name().to_string())
                },
                args: ext.args.iter().map(|a| a.name().to_string()).collect(),
                slots: ABI_SLOTS[..ext.args.len()].to_vec(),
                varargs: ext.varargs,
            },
        ));
    }
    let sig = RENDER.with(|rc| rc.borrow().sigs.get(&t).cloned())?;
    Some((
        name,
        CallSig {
            ret: if sig.ret {
                Some("uint64_t".to_string())
            } else {
                None
            },
            args: sig.arg_types.iter().map(|a| a.name().to_string()).collect(),
            slots: sig.args.clone(),
            varargs: false,
        },
    ))
}

fn call_arg_text(ty: &str, reg: &str) -> String {
    match ty {
        "uint64_t" | "size_t" => reg.to_string(),
        _ if ty.ends_with('*') => format!("({ty}){reg}"),
        _ => format!("({ty}){reg}"),
    }
}

pub fn call_stmt_text(cs: &CallSig, name: &str) -> String {
    let mut parts: Vec<String> = cs
        .slots
        .iter()
        .zip(cs.args.iter())
        .map(|(s, ty)| call_arg_text(ty, reg_name(*s, 8, 0)))
        .collect();
    if cs.varargs {
        parts.push("...".to_string());
    }
    let arglist = parts.join(", ");
    match &cs.ret {
        Some(r) => format!("rax = ({r}){name}({arglist});"),
        None => format!("{name}({arglist});"),
    }
}

pub fn call_proto_text(cs: &CallSig, name: &str) -> String {
    let mut parts: Vec<String> = cs
        .slots
        .iter()
        .zip(cs.args.iter())
        .map(|(s, ty)| {
            let reg = reg_name(*s, 8, 0);
            if ty.ends_with('*') {
                format!("{ty}{reg}")
            } else {
                format!("{ty} {reg}")
            }
        })
        .collect();
    if cs.varargs {
        parts.push("...".to_string());
    }
    let ret = cs.ret.clone().unwrap_or_else(|| "void".to_string());
    format!("{ret} {name}({});", parts.join(", "))
}

fn field_text_for(addr: &Expr, size: u8) -> Option<String> {
    let (slot, off) = structs::addr_base(addr)?;
    RENDER.with(|rc| {
        let rc = rc.borrow();
        let fi = rc.frame.as_ref()?;
        if structs::FRAME_SLOTS.contains(&slot) {
            let f = fi.locals.get(&off)?;
            if f.size != size {
                return None;
            }
            Some(structs::local_name(off))
        } else {
            let root = *fi.canonical.get(&slot)?;
            let def = fi.structs.get(&root)?;
            let f = def.fields.get(&off)?;
            if f.size != size {
                return None;
            }
            let base = reg_name(slot, 8, 0);
            let sname = format!("s_{}", reg_name(root, 8, 0));
            Some(format!(
                "(({} *){})->{}",
                sname,
                base,
                structs::field_name(off)
            ))
        }
    })
}

pub fn type_name(size: u8, signed: bool) -> &'static str {
    match (size, signed) {
        (1, false) => "uint8_t",
        (1, true) => "int8_t",
        (2, false) => "uint16_t",
        (2, true) => "int16_t",
        (4, false) => "uint32_t",
        (4, true) => "int32_t",
        (16, false) => "__m128",
        (16, true) => "__m128",
        (32, false) => "__m256",
        (32, true) => "__m256",
        (_, false) => "uint64_t",
        (_, true) => "int64_t",
    }
}

fn imm_str(v: i64) -> String {
    if (0..10).contains(&v) {
        format!("{v}")
    } else if v < 0 {
        format!("-0x{:x}", (v as i128).unsigned_abs())
    } else {
        format!("0x{v:x}")
    }
}

fn var_str(r: &Reg) -> String {
    if r.slot >= 40 || r.is_flag() {
        return r.name().to_string();
    }
    if r.slot == crate::core::RIP_SLOT {
        return "rip".to_string();
    }
    let base = reg_name(r.slot, 8, 0);
    match (r.size, r.offset) {
        (8, 0) => base.to_string(),
        (4, 0) => format!("(uint32_t){base}"),
        (2, 0) => format!("(uint16_t){base}"),
        (1, 0) => format!("(uint8_t){base}"),
        (1, 1) => format!("(uint8_t)({base} >> 8)"),
        (2, 2) => format!("(uint16_t)({base} >> 16)"),
        _ => format!("(uint64_t){base}"),
    }
}

fn cond_sym(c: Cond) -> &'static str {
    match c {
        Cond::E => "==",
        Cond::Ne => "!=",
        Cond::B => "<",
        Cond::Be => "<=",
        Cond::A => ">",
        Cond::Ae => ">=",
        Cond::L => "<",
        Cond::Le => "<=",
        Cond::G => ">",
        Cond::Ge => ">=",
        _ => "??",
    }
}

fn signed_cast(e: &Expr) -> String {
    let size = e.size();
    let inner = emit(e, 0);
    match size {
        8 => format!("(int64_t)({inner})"),
        4 => format!("(int64_t)(int32_t)({inner})"),
        2 => format!("(int64_t)(int16_t)({inner})"),
        _ => format!("(int64_t)(int8_t)({inner})"),
    }
}

fn emit(e: &Expr, min_prec: u8) -> String {
    let (text, prec) = render(e);
    if prec < min_prec {
        format!("({text})")
    } else {
        text
    }
}

fn render(e: &Expr) -> (String, u8) {
    match e {
        Expr::Imm(v, _) => {
            if let Some(s) = string_literal_at(*v) {
                (s, 100)
            } else {
                (imm_str(*v), 100)
            }
        }
        Expr::Var(r) => (var_str(r), 100),
        Expr::Load(addr, size) => {
            if let Some(t) = field_text_for(addr, *size) {
                return (t, 95);
            }
            let a = emit(addr, 0);
            (format!("*({} *)({a})", type_name(*size, false)), 95)
        }
        Expr::Bin(op, a, b, s) => {
            let bits = (*s as u32) * 8;
            match op {
                BinOp::Rol | BinOp::Ror => {
                    let f = if *op == BinOp::Rol { "rotl" } else { "rotr" };
                    let l = emit(a, 0);
                    let r = emit(b, 0);
                    (format!("{f}{bits}({l}, {r})"), 95)
                }
                _ => {
                    let prec = match op {
                        BinOp::Mul | BinOp::UDiv | BinOp::UMod | BinOp::SDiv | BinOp::SMod => 70,
                        BinOp::Add | BinOp::Sub => 60,
                        BinOp::Shl | BinOp::Shr | BinOp::Sar => 55,
                        BinOp::And => 50,
                        BinOp::Xor => 45,
                        BinOp::Or => 40,
                        BinOp::Rol | BinOp::Ror => 95,
                    };
                    let l = emit(a, prec);
                    let r = emit(b, prec + 1);
                    (format!("{l} {} {r}", op.symbol()), prec)
                }
            }
        }
        Expr::Un(op, a, s) => {
            let inner = emit(a, 95);
            match op {
                UnOp::Not => {
                    if *s == 1 {
                        (format!("!{inner}"), 90)
                    } else {
                        (format!("~{inner}"), 90)
                    }
                }
                UnOp::Neg => (format!("-{inner}"), 90),
                UnOp::Bswap => (format!("bswap{bits}({inner})", bits = (*s as u32) * 8), 95),
            }
        }
        Expr::Cast {
            e: inner,
            to,
            signed,
            from: _,
        } => {
            let t = type_name(*to, *signed);
            let body = emit(inner, 0);
            (format!("({t})({body})"), 95)
        }
        Expr::Cond { c, a, b } => {
            let sym = cond_sym(*c);
            let (la, lb) = match c {
                Cond::L | Cond::G | Cond::Le | Cond::Ge => (signed_cast(a), signed_cast(b)),
                _ => (emit(a, 25), emit(b, 26)),
            };
            (format!("{la} {sym} {lb}"), 20)
        }
    }
}

pub fn expr_str(e: &Expr) -> String {
    emit(e, 0)
}

fn set_line(r: &Reg, e: &Expr) -> String {
    let val = expr_str(e);
    if r.slot >= 40 || r.is_flag() {
        return format!("{} = {val};", r.name());
    }
    let base = reg_name(r.slot, 8, 0);
    match (r.size, r.offset) {
        (8, _) => format!("{base} = {val};"),
        (4, 0) => format!("{base} = (uint64_t)({val});"),
        (2, 0) => format!("{base} = ({base} & ~0xffffULL) | (uint64_t)(uint16_t)({val});"),
        (1, 0) => format!("{base} = ({base} & ~0xffULL) | (uint64_t)(uint8_t)({val});"),
        (1, 1) => format!("{base} = ({base} & ~0xff00ULL) | ((uint64_t)(uint8_t)({val}) << 8);"),
        (2, 2) => {
            format!("{base} = ({base} & ~0xffff0000ULL) | ((uint64_t)(uint16_t)({val}) << 16);")
        }
        _ => format!("{base} = {val};"),
    }
}

pub fn stmt_str(s: &Stmt, names: &HashMap<u64, String>) -> String {
    match s {
        Stmt::Set(r, e) => set_line(r, e),
        Stmt::Op(r, t) => format!("{} = {t};", var_str(r)),
        Stmt::Store(addr, size, val) => {
            let v = emit(val, 0);
            if let Some(t) = field_text_for(addr, *size) {
                return format!("{t} = ({v});");
            }
            let a = emit(addr, 0);
            format!("*({} *)({a}) = ({v});", type_name(*size, false))
        }
        Stmt::Cmov(c, d, src) => {
            let cond = expr_str(c);
            let sv = emit(src, 0);
            if d.slot >= 40 || d.is_flag() {
                let cur = d.name();
                format!("{} = ({cond}) ? ({sv}) : {cur};", d.name())
            } else {
                let base = reg_name(d.slot, 8, 0);
                let cur = var_str(d);
                let _ = base;
                match (d.size, d.offset) {
                    (8, _) => format!("{base} = ({cond}) ? ({sv}) : {cur};"),
                    (4, 0) => format!("{base} = (uint64_t)(({cond}) ? ({sv}) : {cur});"),
                    _ => format!("{base} = ({cond}) ? ({sv}) : {cur};"),
                }
            }
        }
        Stmt::Call(Some(t), None) => {
            let name = names
                .get(t)
                .cloned()
                .unwrap_or_else(|| format!("sub_{t:x}"));
            match call_info(names, *t) {
                Some((_, cs)) => call_stmt_text(&cs, &name),
                None => format!("{name}();"),
            }
        }
        Stmt::Call(None, Some(raw)) => raw.clone(),
        Stmt::Call(_, _) => String::new(),
        Stmt::Raw(text) => {
            if text.ends_with(';') || text.ends_with('}') {
                text.clone()
            } else {
                format!("{text};")
            }
        }
        Stmt::Nop => String::new(),
    }
}

fn collect(e: &Expr, regs: &mut HashSet<u8>, flags: &mut HashSet<u8>, temps: &mut HashMap<u8, u8>) {
    match e {
        Expr::Var(r) => {
            if r.slot >= crate::core::XMM_BASE {
                return;
            }
            if r.slot >= 40 {
                let cur = temps.entry(r.slot).or_insert(0);
                *cur = (*cur).max(r.size);
            } else if r.is_flag() {
                flags.insert(r.slot);
            } else if r.slot < 16 {
                regs.insert(r.slot);
            }
        }
        Expr::Load(a, _) => collect(a, regs, flags, temps),
        Expr::Bin(_, a, b, _) => {
            collect(a, regs, flags, temps);
            collect(b, regs, flags, temps);
        }
        Expr::Un(_, a, _) => collect(a, regs, flags, temps),
        Expr::Cast { e: a, .. } => collect(a, regs, flags, temps),
        Expr::Cond { a, b, .. } => {
            collect(a, regs, flags, temps);
            collect(b, regs, flags, temps);
        }
        Expr::Imm(_, _) => {}
    }
}

pub fn emit_function(bin: &crate::loader::Binary, f: &IRFunction, ctx: &CallCtx) -> String {
    RENDER.with(|rc| {
        let mut rc = rc.borrow_mut();
        rc.frame = Some(structs::infer(f));
        rc.sigs = ctx.sigs.clone();
        rc.strings = ctx.strings.clone();
    });
    let out = emit_function_inner(bin, f);
    RENDER.with(|rc| {
        let mut rc = rc.borrow_mut();
        rc.frame = None;
        rc.sigs = HashMap::new();
        rc.strings = HashMap::new();
    });
    out
}

fn emit_function_inner(bin: &crate::loader::Binary, f: &IRFunction) -> String {
    let mut f = f.clone();
    let mut rax_def = false;
    let mut xmm0_def = false;
    for b in f.blocks.values() {
        for s in &b.stmts {
            match s {
                Stmt::Set(r, _) | Stmt::Op(r, _) if r.slot == 0 => rax_def = true,
                Stmt::Set(r, _) | Stmt::Op(r, _) if r.slot == crate::core::XMM_BASE => {
                    xmm0_def = true
                }
                _ => {}
            }
        }
    }
    if !rax_def && xmm0_def {
        for b in f.blocks.values_mut() {
            if let Term::Ret(Some(Expr::Var(r))) = &mut b.term {
                if r.slot == 0 {
                    *r = crate::core::Reg::new(crate::core::XMM_BASE, 16);
                }
            }
        }
    }
    let ret_void = !f.has_ret;
    let mut names: HashMap<u64, String> = HashMap::new();
    for s in &bin.symbols {
        names.insert(s.addr, s.name.clone());
    }
    let fname = f
        .name
        .clone()
        .unwrap_or_else(|| format!("sub_{:x}", f.addr));
    names.entry(f.addr).or_insert_with(|| fname.clone());

    let mut regs = HashSet::new();
    let mut flags = HashSet::new();
    let mut temps: HashMap<u8, u8> = HashMap::new();
    for b in f.blocks.values() {
        for s in &b.stmts {
            match s {
                Stmt::Set(r, e) => {
                    if r.slot < crate::core::XMM_BASE {
                        if r.slot >= 40 {
                            let cur = temps.entry(r.slot).or_insert(0);
                            *cur = (*cur).max(r.size);
                        } else if r.is_flag() {
                            flags.insert(r.slot);
                        } else if r.slot < 16 {
                            regs.insert(r.slot);
                        }
                    }
                    collect(e, &mut regs, &mut flags, &mut temps);
                }
                Stmt::Op(r, _) => {
                    if r.slot < 16 {
                        regs.insert(r.slot);
                    } else if r.is_flag() {
                        flags.insert(r.slot);
                    }
                }
                Stmt::Store(a, _, v) => {
                    collect(a, &mut regs, &mut flags, &mut temps);
                    collect(v, &mut regs, &mut flags, &mut temps);
                }
                Stmt::Cmov(c, d, v) => {
                    collect(c, &mut regs, &mut flags, &mut temps);
                    if d.slot >= 40 {
                        let cur = temps.entry(d.slot).or_insert(0);
                        *cur = (*cur).max(d.size);
                    } else if d.slot < 16 {
                        regs.insert(d.slot);
                    }
                    collect(v, &mut regs, &mut flags, &mut temps);
                }
                Stmt::Call(Some(t), None) => {
                    if let Some((_, cs)) = call_info(&names, *t) {
                        for slot in &cs.slots {
                            regs.insert(*slot);
                        }
                    }
                }
                Stmt::Call(_, _) => {}
                Stmt::Raw(_) | Stmt::Nop => {}
            }
        }
        match &b.term {
            Term::Branch(c, _, _) => collect(c, &mut regs, &mut flags, &mut temps),
            Term::Switch(idx, _, _) => collect(idx, &mut regs, &mut flags, &mut temps),
            Term::Ret(Some(v)) => collect(v, &mut regs, &mut flags, &mut temps),
            _ => {}
        }
    }

    let sig = crate::decomp::types::signature(&f);
    let mut out = String::new();
    let ret_ty = if ret_void {
        "void".to_string()
    } else {
        "uint64_t".to_string()
    };
    let args = sig
        .args
        .iter()
        .zip(sig.arg_types.iter())
        .map(|(slot, ty)| {
            let name = reg_name(*slot, 8, 0);
            let t = ty.name();
            if t.ends_with('*') {
                format!("{t}{name}")
            } else {
                format!("{t} {name}")
            }
        })
        .collect::<Vec<_>>()
        .join(", ");
    out.push_str(&format!("{ret_ty} {fname}({args}) {{\n"));
    let frame = RENDER.with(|rc| rc.borrow().frame.clone());
    let mut has_frame_decls = false;
    if let Some(fi) = &frame {
        for (root, def) in &fi.structs {
            let sname = format!("s_{}", reg_name(*root, 8, 0));
            out.push_str("  typedef struct {\n");
            for (off, field) in &def.fields {
                let ty = if field.is_ptr {
                    "char *".to_string()
                } else {
                    type_name(field.size, false).to_string()
                };
                out.push_str(&format!("    {ty} {};\n", structs::field_name(*off)));
            }
            out.push_str(&format!("  }} {sname};\n"));
            has_frame_decls = true;
        }
        for (off, field) in &fi.locals {
            let name = structs::local_name(*off);
            let ty = if field.is_ptr {
                "char *".to_string()
            } else {
                type_name(field.size, false).to_string()
            };
            if ty.ends_with('*') {
                out.push_str(&format!("  {ty}{name};\n"));
            } else {
                out.push_str(&format!("  {ty} {name};\n"));
            }
            has_frame_decls = true;
        }
    }
    let mut sorted_regs: Vec<u8> = regs.into_iter().collect();
    sorted_regs.sort();
    for slot in &sorted_regs {
        let name = reg_name(*slot, 8, 0);
        out.push_str(&format!("  uint64_t {name};\n"));
    }
    let mut sorted_temps: BTreeMap<u8, u8> = temps.into_iter().collect();
    for (slot, size) in &sorted_temps {
        out.push_str(&format!("  {} t{};\n", type_name(*size, false), slot - 40));
    }
    let mut sorted_flags: Vec<u8> = flags.into_iter().collect();
    sorted_flags.sort();
    for slot in &sorted_flags {
        let name = reg_name(*slot, 1, 0);
        out.push_str(&format!("  int {name};\n"));
    }
    if !sorted_regs.is_empty()
        || !sorted_temps.is_empty()
        || !sorted_flags.is_empty()
        || has_frame_decls
    {
        out.push('\n');
    }
    let body = crate::decomp::structure::structure_with_names(&f, &names, ret_void);
    for line in &body {
        if line.is_empty() {
            continue;
        }
        if line.ends_with("{")
            || line.ends_with("}:;")
            || line.ends_with(":;")
            || line == "}"
            || line == "} else {"
        {
            out.push_str(&format!("{line}\n"));
        } else {
            out.push_str(&format!("  {line}\n"));
        }
    }
    out.push_str("}\n");
    let _ = &mut sorted_temps;
    out
}
