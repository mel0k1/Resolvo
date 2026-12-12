use crate::core::{Cond, Reg};
use crate::ir::*;

fn bin_eval(op: BinOp, a: i64, b: i64, size: u8) -> Option<i64> {
    let bits = size as u32 * 8;
    let mask = if size == 8 { -1i64 } else { (1i64 << bits) - 1 };
    let r = match op {
        BinOp::Add => a.wrapping_add(b),
        BinOp::Sub => a.wrapping_sub(b),
        BinOp::Mul => a.wrapping_mul(b),
        BinOp::And => a & b,
        BinOp::Or => a | b,
        BinOp::Xor => a ^ b,
        BinOp::Shl => {
            let k = (b as u64 & 63) as u32;
            ((a as u64) << k) as i64
        }
        BinOp::Shr => {
            let k = (b as u64 & 63) as u32;
            ((a as u64) >> k) as i64
        }
        BinOp::Sar => {
            let k = (b as u64 & 63) as u32;
            a >> k
        }
        BinOp::Rol => {
            let k = (b as u64) % (bits as u64);
            let ua = a as u64 & mask as u64;
            ((ua << k) | (ua >> (bits as u64 - k))) as i64
        }
        BinOp::Ror => {
            let k = (b as u64) % (bits as u64);
            let ua = a as u64 & mask as u64;
            ((ua >> k) | (ua << (bits as u64 - k))) as i64
        }
        BinOp::UDiv => {
            let ua = (a as u64) & mask as u64;
            let ub = (b as u64) & mask as u64;
            if ub == 0 {
                return None;
            }
            (ua / ub) as i64
        }
        BinOp::UMod => {
            let ua = (a as u64) & mask as u64;
            let ub = (b as u64) & mask as u64;
            if ub == 0 {
                return None;
            }
            (ua % ub) as i64
        }
        BinOp::SDiv => {
            let sa = sign_extend(a, size);
            let sb = sign_extend(b, size);
            if sb == 0 {
                return None;
            }
            if sa == min_value(size) && sb == -1 {
                return None;
            }
            sign_extend(sa / sb, size)
        }
        BinOp::SMod => {
            let sa = sign_extend(a, size);
            let sb = sign_extend(b, size);
            if sb == 0 {
                return None;
            }
            if sa == min_value(size) && sb == -1 {
                return None;
            }
            sign_extend(sa % sb, size)
        }
    };
    Some(mask_value(r, size))
}

fn sign_extend(v: i64, size: u8) -> i64 {
    match size {
        1 => v as i8 as i64,
        2 => v as i16 as i64,
        4 => v as i32 as i64,
        _ => v,
    }
}

fn cond_eval(c: Cond, a: i64, b: i64, size: u8) -> Option<i64> {
    let bits = size as u32 * 8;
    let mask = if size == 8 { -1i64 } else { (1i64 << bits) - 1 };
    let ua = (a as u64) & mask as u64;
    let ub = (b as u64) & mask as u64;
    let sa = sign_extend(a, size);
    let sb = sign_extend(b, size);
    let r = match c {
        Cond::E => a == b,
        Cond::Ne => a != b,
        Cond::B => ua < ub,
        Cond::Ae => ua >= ub,
        Cond::Be => ua <= ub,
        Cond::A => ua > ub,
        Cond::L => sa < sb,
        Cond::Ge => sa >= sb,
        Cond::Le => sa <= sb,
        Cond::G => sa > sb,
        _ => return None,
    };
    Some(r as i64)
}

pub fn simplify(e: &Expr) -> Expr {
    match e {
        Expr::Imm(v, s) => Expr::imm(*v, *s),
        Expr::Var(r) => Expr::var(*r),
        Expr::Load(a, s) => Expr::Load(Box::new(simplify(a)), *s),
        Expr::Bin(op, a, b, s) => {
            let sa = simplify(a);
            let sb = simplify(b);
            let size = *s;
            let ai = sa.as_imm();
            let bi = sb.as_imm();
            if let (Some(x), Some(y)) = (ai, bi) {
                if let Some(v) = bin_eval(*op, x, y, size) {
                    return Expr::imm(v, size);
                }
            }
            match op {
                BinOp::Add => {
                    if bi == Some(0) {
                        return sa;
                    }
                    if ai == Some(0) {
                        return sb;
                    }
                }
                BinOp::Sub => {
                    if bi == Some(0) {
                        return sa;
                    }
                    if sa == sb {
                        return Expr::imm(0, size);
                    }
                }
                BinOp::Mul => {
                    if ai == Some(0) || bi == Some(0) {
                        return Expr::imm(0, size);
                    }
                    if ai == Some(1) {
                        return sb;
                    }
                    if bi == Some(1) {
                        return sa;
                    }
                    if ai == Some(-1) {
                        return Expr::un(UnOp::Neg, sb, size);
                    }
                    if bi == Some(-1) {
                        return Expr::un(UnOp::Neg, sa, size);
                    }
                }
                BinOp::And => {
                    if ai == Some(0) || bi == Some(0) {
                        return Expr::imm(0, size);
                    }
                    let full = if size == 8 {
                        -1i64
                    } else {
                        (1i64 << (size * 8)) - 1
                    };
                    if ai == Some(full) {
                        return sb;
                    }
                    if bi == Some(full) {
                        return sa;
                    }
                    if sa == sb {
                        return sa;
                    }
                }
                BinOp::Or => {
                    if ai == Some(0) {
                        return sb;
                    }
                    if bi == Some(0) {
                        return sa;
                    }
                    let full = if size == 8 {
                        -1i64
                    } else {
                        (1i64 << (size * 8)) - 1
                    };
                    if (ai == Some(full) || bi == Some(full)) && size == 8 {
                        return Expr::imm(-1, 8);
                    }
                    if sa == sb {
                        return sa;
                    }
                }
                BinOp::Xor => {
                    if ai == Some(0) {
                        return sb;
                    }
                    if bi == Some(0) {
                        return sa;
                    }
                    if sa == sb {
                        return Expr::imm(0, size);
                    }
                }
                BinOp::Shl | BinOp::Shr | BinOp::Sar => {
                    if bi == Some(0) {
                        return sa;
                    }
                }
                _ => {}
            }
            Expr::Bin(*op, Box::new(sa), Box::new(sb), size)
        }
        Expr::Un(op, a, s) => {
            let sa = simplify(a);
            if let Some(v) = sa.as_imm() {
                match op {
                    UnOp::Neg => return Expr::imm(mask_value(v.wrapping_neg(), *s), *s),
                    UnOp::Not => return Expr::imm(mask_value(!v, *s), *s),
                    UnOp::Bswap => {
                        let bytes = v.to_le_bytes();
                        let mut arr = [0u8; 8];
                        arr[..*s as usize].copy_from_slice(&bytes[..*s as usize]);
                        arr[..*s as usize].reverse();
                        let mut le = [0u8; 8];
                        le[..*s as usize].copy_from_slice(&arr[..*s as usize]);
                        return Expr::imm(i64::from_le_bytes(le), *s);
                    }
                }
            }
            Expr::Un(*op, Box::new(sa), *s)
        }
        Expr::Cast {
            e,
            from,
            to,
            signed,
        } => {
            let se = simplify(e);
            let f = *from;
            let t = *to;
            if f == t {
                return se;
            }
            if let Some(v) = se.as_imm() {
                let ext = if *signed {
                    match f {
                        1 => v as i8 as i64,
                        2 => v as i16 as i64,
                        4 => v as i32 as i64,
                        _ => v,
                    }
                } else {
                    let mask = if f == 8 { -1i64 } else { (1i64 << (f * 8)) - 1 };
                    v & mask
                };
                return Expr::imm(mask_value(ext, t), t);
            }
            if let Expr::Cast {
                e: inner,
                from: f2,
                to: _t2,
                signed: s2,
            } = &se
            {
                if f2 >= &t || (f2 == &f && s2 == signed) {
                    return Expr::Cast {
                        e: inner.clone(),
                        from: *f2,
                        to: t,
                        signed: *s2,
                    };
                }
            }
            Expr::Cast {
                e: Box::new(se),
                from: f,
                to: t,
                signed: *signed,
            }
        }
        Expr::Cond { c, a, b } => {
            let sa = simplify(a);
            let sb = simplify(b);
            let size = sa.size();
            if let (Some(x), Some(y)) = (sa.as_imm(), sb.as_imm()) {
                if let Some(v) = cond_eval(*c, x, y, size) {
                    return Expr::imm(v, 1);
                }
            }
            if sa == sb {
                if matches!(*c, Cond::E | Cond::Ae | Cond::Ge) {
                    return Expr::imm(1, 1);
                }
                if matches!(
                    *c,
                    Cond::Ne | Cond::B | Cond::L | Cond::Be | Cond::Le | Cond::A | Cond::G
                ) {
                    return Expr::imm(0, 1);
                }
            }
            if let Expr::Imm(x, xs) = &sa {
                if let Expr::Imm(y, ys) = &sb {
                    let _ = (x, xs, y, ys);
                }
            }
            Expr::Cond {
                c: *c,
                a: Box::new(sa),
                b: Box::new(sb),
            }
        }
    }
}

pub fn simplify_stmt(s: &mut Stmt) {
    match s {
        Stmt::Set(_, e) | Stmt::Store(_, _, e) => *e = simplify(e),
        Stmt::Cmov(c, _, v) => {
            *c = simplify(c);
            *v = simplify(v);
        }
        _ => {}
    }
}

pub fn simplify_function(f: &mut IRFunction) {
    for b in f.blocks.values_mut() {
        for s in &mut b.stmts {
            simplify_stmt(s);
        }
        match &mut b.term {
            Term::Branch(c, t, fl) => {
                *c = simplify(c);
                let _ = (t, fl);
            }
            Term::Switch(idx, _, _) => *idx = simplify(idx),
            Term::Ret(Some(v)) => *v = simplify(v),
            _ => {}
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
enum Val {
    Const(i64),
    Copy(Reg),
    Unknown,
}

use std::collections::HashMap;

#[derive(Clone, Debug)]
struct Env {
    slots: HashMap<u8, Val>,
}

impl Env {
    fn new() -> Env {
        Env {
            slots: HashMap::new(),
        }
    }

    fn get(&self, slot: u8) -> Val {
        self.slots.get(&slot).cloned().unwrap_or(Val::Unknown)
    }

    fn kill(&mut self, slot: u8) {
        self.slots.remove(&slot);
    }

    fn merge(&self, other: &Env) -> Env {
        let mut out = Env::new();
        for (k, v) in &self.slots {
            if other.slots.get(k) == Some(v) {
                out.slots.insert(*k, v.clone());
            }
        }
        out
    }
}

fn eval(e: &Expr, env: &Env) -> Option<i64> {
    match e {
        Expr::Imm(v, _) => Some(*v),
        Expr::Var(r) => match env.get(r.slot) {
            Val::Const(c) => {
                let shift = r.offset as u32 * 8;
                let bits = r.size as u32 * 8;
                let m = if bits >= 64 {
                    u64::MAX
                } else {
                    (1u64 << bits) - 1
                };
                Some(((c as u64) >> shift & m) as i64)
            }
            Val::Copy(src) => {
                let mut cur = src;
                for _ in 0..8 {
                    if cur.size != r.size || cur.offset != r.offset {
                        return None;
                    }
                    match env.get(cur.slot) {
                        Val::Const(c) => {
                            let shift = cur.offset as u32 * 8;
                            let bits = cur.size as u32 * 8;
                            let m = if bits >= 64 {
                                u64::MAX
                            } else {
                                (1u64 << bits) - 1
                            };
                            return Some(((c as u64) >> shift & m) as i64);
                        }
                        Val::Copy(next) => cur = next,
                        Val::Unknown => return None,
                    }
                }
                None
            }
            Val::Unknown => None,
        },
        Expr::Load(_, _) => None,
        Expr::Bin(op, a, b, s) => {
            let x = eval(a, env)?;
            let y = eval(b, env)?;
            bin_eval(*op, x, y, *s)
        }
        Expr::Un(op, a, s) => {
            let x = eval(a, env)?;
            match op {
                UnOp::Neg => Some(mask_value(x.wrapping_neg(), *s)),
                UnOp::Not => Some(mask_value(!x, *s)),
                UnOp::Bswap => None,
            }
        }
        Expr::Cast {
            e,
            from,
            to,
            signed,
        } => {
            let x = eval(e, env)?;
            let ext = if *signed {
                match from {
                    1 => x as i8 as i64,
                    2 => x as i16 as i64,
                    4 => x as i32 as i64,
                    _ => x,
                }
            } else {
                let m = if *from == 8 {
                    -1i64
                } else {
                    (1i64 << (from * 8)) - 1
                };
                x & m
            };
            Some(mask_value(ext, *to))
        }
        Expr::Cond { c, a, b } => {
            let x = eval(a, env)?;
            let y = eval(b, env)?;
            cond_eval(*c, x, y, a.size())
        }
    }
}

fn rewrite_vars(e: &mut Expr, env: &Env) {
    match e {
        Expr::Var(r) => {
            if let Val::Const(c) = env.get(r.slot) {
                let shift = r.offset as u32 * 8;
                let bits = r.size as u32 * 8;
                let m = if bits >= 64 {
                    u64::MAX
                } else {
                    (1u64 << bits) - 1
                };
                let v = ((c as u64) >> shift & m) as i64;
                *e = Expr::imm(v, r.size);
            } else if let Val::Copy(src) = env.get(r.slot) {
                if src.size == r.size && src.offset == r.offset {
                    *e = Expr::var(src);
                }
            }
        }
        Expr::Load(a, _) => rewrite_vars(a, env),
        Expr::Bin(_, a, b, _) => {
            rewrite_vars(a, env);
            rewrite_vars(b, env);
        }
        Expr::Un(_, a, _) => rewrite_vars(a, env),
        Expr::Cast { e: a, .. } => rewrite_vars(a, env),
        Expr::Cond { a, b, .. } => {
            rewrite_vars(a, env);
            rewrite_vars(b, env);
        }
        Expr::Imm(_, _) => {}
    }
}

fn rewrite_stmt(s: &mut Stmt, env: &Env) {
    match s {
        Stmt::Set(_, e) | Stmt::Store(_, _, e) => rewrite_vars(e, env),
        Stmt::Cmov(c, _, v) => {
            rewrite_vars(c, env);
            rewrite_vars(v, env);
        }
        _ => {}
    }
}

fn def_slot(r: &Reg) -> u8 {
    r.slot
}

fn update_env(s: &Stmt, env: &mut Env) {
    match s {
        Stmt::Set(r, e) => {
            let v = match eval(e, env) {
                Some(c) => Val::Const(store_masked(c, r, env)),
                None => match e {
                    Expr::Var(src)
                        if src.size == r.size
                            && src.offset == r.offset
                            && !r.is_flag()
                            && src.slot < 40
                            && src.slot != r.slot =>
                    {
                        Val::Copy(*src)
                    }
                    _ => Val::Unknown,
                },
            };
            env.slots.retain(|_, val| match val {
                Val::Copy(src) => src.slot != r.slot,
                Val::Const(_) | Val::Unknown => true,
            });
            if v == Val::Unknown {
                env.kill(def_slot(r));
            } else {
                env.slots.insert(def_slot(r), v);
            }
        }
        Stmt::Cmov(_, d, _) => {
            env.slots.retain(|_, val| match val {
                Val::Copy(src) => src.slot != d.slot,
                Val::Const(_) | Val::Unknown => true,
            });
            env.kill(def_slot(d));
        }
        Stmt::Call(_, _) => {
            for slot in [0u8, 1, 2, 6, 7, 8, 9, 10, 11] {
                env.slots.retain(|_, val| match val {
                    Val::Copy(src) => src.slot != slot,
                    Val::Const(_) | Val::Unknown => true,
                });
                env.kill(slot);
            }
            for slot in FLAG_CF..=FLAG_PF {
                env.kill(slot);
            }
        }
        Stmt::Raw(_) => {
            env.slots.clear();
        }
        Stmt::Store(_, _, _) | Stmt::Nop => {}
    }
}

fn store_masked(c: i64, r: &Reg, env: &Env) -> i64 {
    match r.size {
        8 => c,
        4 => c & 0xffff_ffff,
        2 | 1 => match env.get(r.slot) {
            Val::Const(prev) => {
                let lo = r.offset as u32 * 8;
                let bits = r.size as u32 * 8;
                let m = (1u64 << bits) - 1;
                let keep = ((prev as u64) & !(m << lo)) as i64;
                keep | (((c as u64) & m) << lo) as i64
            }
            _ => c,
        },
        _ => c,
    }
}

fn entry_of(f: &IRFunction) -> u64 {
    if f.blocks.contains_key(&f.addr) {
        f.addr
    } else {
        *f.blocks.keys().next().unwrap()
    }
}

pub fn propagate(f: &mut IRFunction, fold: bool) {
    if f.blocks.is_empty() {
        return;
    }
    let entry = entry_of(f);
    let mut preds: HashMap<u64, Vec<u64>> = HashMap::new();
    let addrs0: Vec<u64> = f.blocks.keys().copied().collect();
    for a in &addrs0 {
        for t in successors(&f.blocks[a]) {
            preds.entry(t).or_default().push(*a);
        }
    }
    let mut envs: HashMap<u64, Env> = HashMap::new();
    for _round in 0..10 {
        let mut changed = false;
        for addr in &addrs0 {
            let mut in_env = Env::new();
            let pred_list = preds.get(addr).cloned().unwrap_or_default();
            if addr == &entry || pred_list.is_empty() {
                in_env = Env::new();
            } else {
                let mut have_any = false;
                for p in &pred_list {
                    if let Some(pe) = envs.get(p) {
                        if !have_any {
                            in_env = (*pe).clone();
                            have_any = true;
                        } else {
                            in_env = in_env.merge(pe);
                        }
                    }
                }
                if !have_any {
                    in_env = Env::new();
                }
            }
            let b = f.blocks.get_mut(addr).unwrap();
            for s in &mut b.stmts {
                simplify_stmt(s);
                update_env(s, &mut in_env);
            }
            match &mut b.term {
                Term::Branch(c, _, _) => {
                    *c = simplify(c);
                }
                _ => {}
            }
            let out_env = in_env;
            match envs.get(addr) {
                None => {
                    envs.insert(*addr, out_env);
                    changed = true;
                }
                Some(old) => {
                    let merged = old.merge(&out_env);
                    let equal = merged.slots.len() == old.slots.len()
                        && merged
                            .slots
                            .iter()
                            .all(|(k, v)| old.slots.get(k) == Some(v));
                    if !equal {
                        envs.insert(*addr, merged);
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    if fold {
        for addr in &addrs0 {
            let mut in_env = Env::new();
            let pred_list = preds.get(addr).cloned().unwrap_or_default();
            if addr == &entry || pred_list.is_empty() {
                in_env = Env::new();
            } else {
                let mut have_any = false;
                for p in &pred_list {
                    if let Some(pe) = envs.get(p) {
                        if !have_any {
                            in_env = (*pe).clone();
                            have_any = true;
                        } else {
                            in_env = in_env.merge(pe);
                        }
                    }
                }
                if !have_any {
                    in_env = Env::new();
                }
            }
            let b = f.blocks.get_mut(addr).unwrap();
            for s in &mut b.stmts {
                rewrite_stmt(s, &in_env);
                simplify_stmt(s);
                update_env(s, &mut in_env);
            }
            match &mut b.term {
                Term::Branch(c, t, fl) => {
                    rewrite_vars(c, &in_env);
                    *c = simplify(c);
                    if let Some(v) = eval(c, &in_env) {
                        let target = if v != 0 { *t } else { *fl };
                        b.term = Term::Goto(target);
                    }
                }
                Term::Switch(idx, _, _) => rewrite_vars(idx, &in_env),
                Term::Ret(Some(v)) => rewrite_vars(v, &in_env),
                _ => {}
            }
        }
    }
}

pub fn successors(b: &IRBlock) -> Vec<u64> {
    match &b.term {
        Term::Branch(_, t, fl) => vec![*t, *fl],
        Term::Goto(t) => vec![*t],
        Term::Fall(t) => vec![*t],
        Term::Switch(_, cases, def) => {
            let mut v: Vec<u64> = cases.iter().map(|(_, t)| *t).collect();
            if let Some(d) = def {
                v.push(*d);
            }
            v
        }
        _ => vec![],
    }
}

pub fn clean_flow(f: &mut IRFunction) {
    if f.blocks.is_empty() {
        return;
    }
    let entry = entry_of(f);
    let mut reachable = std::collections::HashSet::new();
    let mut work = vec![entry];
    while let Some(a) = work.pop() {
        if !reachable.insert(a) {
            continue;
        }
        if let Some(b) = f.blocks.get(&a) {
            for t in successors(b) {
                work.push(t);
            }
        }
    }
    f.blocks.retain(|a, _| reachable.contains(a));
}

fn used_slots_mask(e: &Expr, slots: &mut HashMap<u8, u64>) {
    match e {
        Expr::Var(r) => {
            let bits = r.size as u32 * 8;
            let m = if bits >= 64 {
                u64::MAX
            } else {
                (1u64 << bits) - 1
            };
            let m2 = m << (r.offset as u32 * 8);
            *slots.entry(r.slot).or_insert(0) |= m2;
        }
        Expr::Load(a, _) => used_slots_mask(a, slots),
        Expr::Bin(_, a, b, _) => {
            used_slots_mask(a, slots);
            used_slots_mask(b, slots);
        }
        Expr::Un(_, a, _) => used_slots_mask(a, slots),
        Expr::Cast { e: a, .. } => used_slots_mask(a, slots),
        Expr::Cond { a, b, .. } => {
            used_slots_mask(a, slots);
            used_slots_mask(b, slots);
        }
        Expr::Imm(_, _) => {}
    }
}

fn stmt_uses(s: &Stmt, out: &mut HashMap<u8, u64>) {
    match s {
        Stmt::Set(_, e) | Stmt::Store(_, _, e) => used_slots_mask(e, out),
        Stmt::Cmov(c, _, v) => {
            used_slots_mask(c, out);
            used_slots_mask(v, out);
        }
        Stmt::Raw(_) => {
            for slot in 0..16u8 {
                out.insert(slot, u64::MAX);
            }
            for slot in FLAG_CF..=FLAG_PF {
                out.insert(slot, 1);
            }
        }
        Stmt::Call(Some(_), _) => {
            for slot in crate::decomp::types::ABI_SLOTS {
                out.insert(slot, u64::MAX);
            }
        }
        Stmt::Call(_, _) | Stmt::Nop => {}
    }
}

fn term_uses(t: &Term, out: &mut HashMap<u8, u64>) {
    match t {
        Term::Branch(c, _, _) => used_slots_mask(c, out),
        Term::Switch(idx, _, _) => used_slots_mask(idx, out),
        Term::Ret(Some(v)) => used_slots_mask(v, out),
        _ => {}
    }
}

fn def_mask(r: &Reg) -> u64 {
    match (r.size, r.offset) {
        (8, _) => u64::MAX,
        (4, 0) => 0xffff_ffff_ffff_ffffu64,
        (4, 4) => 0xffff_ffff_0000_0000u64,
        (2, 0) => 0xffff,
        (2, 2) => 0xffff_0000,
        (2, 4) => 0xffff_0000_0000,
        (2, 6) => 0xffff_0000_0000_0000,
        (1, 0) => 0xff,
        (1, 1) => 0xff00,
        (1, 2) => 0xff_0000,
        (1, 3) => 0xff00_0000,
        (1, 4) => 0xff_0000_0000,
        (1, 5) => 0xff00_0000_0000,
        (1, 6) => 0xff_0000_0000_0000,
        (1, 7) => 0xff00_0000_0000_0000,
        _ => u64::MAX,
    }
}

const CALLER_SAVED: [u8; 9] = [0, 1, 2, 6, 7, 8, 9, 10, 11];

pub fn dead_code(f: &mut IRFunction) {
    let addrs: Vec<u64> = f.blocks.keys().copied().collect();
    let mut live_in: HashMap<u64, HashMap<u8, u64>> = HashMap::new();
    let mut live_out: HashMap<u64, HashMap<u8, u64>> = HashMap::new();
    for _round in 0..12 {
        let mut changed = false;
        for addr in addrs.iter().rev() {
            let b = match f.blocks.get(addr) {
                Some(b) => b.clone(),
                None => continue,
            };
            let mut out_map: HashMap<u8, u64> = HashMap::new();
            for t in successors(&b) {
                if let Some(lin) = live_in.get(&t) {
                    for (k, v) in lin {
                        *out_map.entry(*k).or_insert(0) |= v;
                    }
                }
            }
            let mut cur = out_map.clone();
            term_uses(&b.term, &mut cur);
            for s in b.stmts.iter().rev() {
                match s {
                    Stmt::Set(r, _) => {
                        let dm = def_mask(r);
                        let live_part = dm & *cur.get(&r.slot).unwrap_or(&0);
                        if live_part != 0 {
                            *cur.entry(r.slot).or_insert(0) &= !dm;
                        } else {
                            *cur.entry(r.slot).or_insert(0) &= !dm;
                        }
                    }
                    Stmt::Cmov(_, d, _) => {
                        let dm = def_mask(d);
                        *cur.entry(d.slot).or_insert(0) &= !dm;
                    }
                    Stmt::Call(_, _) => {
                        for slot in CALLER_SAVED {
                            cur.remove(&slot);
                        }
                        for slot in FLAG_CF..=FLAG_PF {
                            cur.remove(&slot);
                        }
                    }
                    _ => {}
                }
                stmt_uses(s, &mut cur);
            }
            let in_map = cur;
            let old_in = live_in.get(addr);
            let same = old_in.map(|o| {
                o.len() == in_map.len() && o.iter().all(|(k, v)| in_map.get(k) == Some(v))
            });
            if same != Some(true) {
                changed = true;
            }
            live_in.insert(*addr, in_map);
            live_out.insert(*addr, out_map);
        }
        if !changed {
            break;
        }
    }
    for (addr, b) in f.blocks.iter_mut() {
        let mut live = live_out.get(addr).cloned().unwrap_or_default();
        term_uses(&b.term, &mut live);
        let n = b.stmts.len();
        let mut keep = vec![true; n];
        for i in (0..n).rev() {
            match &b.stmts[i] {
                Stmt::Set(r, _) => {
                    let dm = def_mask(r);
                    let used = dm & *live.get(&r.slot).unwrap_or(&0);
                    keep[i] = used != 0;
                    *live.entry(r.slot).or_insert(0) &= !dm;
                }
                Stmt::Cmov(_, d, _) => {
                    let dm = def_mask(d);
                    let used = dm & *live.get(&d.slot).unwrap_or(&0);
                    keep[i] = used != 0;
                    *live.entry(d.slot).or_insert(0) &= !dm;
                }
                Stmt::Call(_, _) => {
                    for slot in CALLER_SAVED {
                        live.remove(&slot);
                    }
                    for slot in FLAG_CF..=FLAG_PF {
                        live.remove(&slot);
                    }
                }
                _ => {}
            }
            stmt_uses(&b.stmts[i], &mut live);
        }
        let mut j = 0;
        b.stmts.retain(|_| {
            let k = keep[j];
            j += 1;
            k
        });
    }
}
