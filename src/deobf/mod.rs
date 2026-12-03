use crate::analysis::Program;
use crate::decomp::flow;
use crate::ir::*;
use crate::loader::Binary;
use std::collections::{BTreeMap, HashMap, HashSet};

#[cfg(feature = "emul")]
pub mod emul;

#[derive(Default, Clone)]
pub struct PassReport {
    pub passes: Vec<PassSummary>,
}

#[derive(Clone)]
pub struct PassSummary {
    pub name: String,
    pub notes: Vec<String>,
}

#[cfg(feature = "emul")]
pub const ALL_PASSES: [&str; 7] = [
    "junk",
    "emul",
    "opaque",
    "constprop",
    "threads",
    "unflat",
    "strings",
];
#[cfg(not(feature = "emul"))]
pub const ALL_PASSES: [&str; 6] = [
    "junk",
    "opaque",
    "constprop",
    "threads",
    "unflat",
    "strings",
];

pub fn parse_passes(spec: Option<&str>) -> Vec<String> {
    match spec {
        None => ALL_PASSES.iter().map(|s| s.to_string()).collect(),
        Some(s) => s
            .split(',')
            .map(|p| p.trim().to_lowercase())
            .filter(|p| ALL_PASSES.contains(&p.as_str()))
            .collect(),
    }
}

pub struct FuncDiff {
    pub addr: u64,
    pub name: Option<String>,
    pub blocks_before: usize,
    pub blocks_after: usize,
    pub stmts_before: usize,
    pub stmts_after: usize,
    pub branches_before: usize,
    pub branches_after: usize,
}

fn func_stats(f: &IRFunction) -> (usize, usize, usize) {
    let blocks = f.blocks.len();
    let mut stmts = 0usize;
    let mut branches = 0usize;
    for b in f.blocks.values() {
        stmts += b.stmts.len();
        if matches!(b.term, Term::Branch(_, _, _)) {
            branches += 1;
        }
    }
    (blocks, stmts, branches)
}

pub fn run_on_program(
    bin: &Binary,
    prog: &Program,
    passes: &[String],
) -> (Vec<IRFunction>, PassReport, Vec<FuncDiff>) {
    let mut report = PassReport::default();
    let mut funcs: Vec<IRFunction> = prog.funcs.iter().map(crate::ir::lift_function).collect();
    let before: Vec<(u64, usize, usize, usize)> = funcs
        .iter()
        .map(|f| (f.addr, func_stats(f).0, func_stats(f).1, func_stats(f).2))
        .collect();
    for f in &mut funcs {
        f.has_ret = crate::decomp::types::signature(f).ret;
    }
    for name in passes {
        let mut notes = Vec::new();
        match name.as_str() {
            "junk" => junk_pass(&mut funcs, &mut notes),
            #[cfg(feature = "emul")]
            "emul" => crate::deobf::emul::emul_pass(bin, prog, &mut funcs, &mut notes),
            #[cfg(not(feature = "emul"))]
            "emul" => notes.push("emul needs a build with --features emul".to_string()),
            "opaque" => opaque_pass(&mut funcs, &mut notes),
            "constprop" => constprop_pass(&mut funcs, &mut notes),
            "threads" => threads_pass(&mut funcs, &mut notes),
            "unflat" => unflat_pass(&mut funcs, &mut notes),
            "strings" => strings_pass(bin, &funcs, &mut notes),
            _ => {}
        }
        report.passes.push(PassSummary {
            name: name.clone(),
            notes,
        });
    }
    let mut diffs = Vec::new();
    for f in &funcs {
        if let Some(&(_, bl, st, br)) = before.iter().find(|(a, _, _, _)| *a == f.addr) {
            let (abl, ast, abr) = func_stats(f);
            if abl != bl || ast != st || abr != br {
                diffs.push(FuncDiff {
                    addr: f.addr,
                    name: f.name.clone(),
                    blocks_before: bl,
                    blocks_after: abl,
                    stmts_before: st,
                    stmts_after: ast,
                    branches_before: br,
                    branches_after: abr,
                });
            }
        }
    }
    (funcs, report, diffs)
}

fn junk_pass(funcs: &mut Vec<IRFunction>, notes: &mut Vec<String>) {
    let mut removed = 0usize;
    for f in funcs.iter_mut() {
        for b in f.blocks.values_mut() {
            let before = b.stmts.len();
            b.stmts.retain(|s| !matches!(s, Stmt::Nop));
            b.stmts.retain(|s| match s {
                Stmt::Set(r, e) => !matches!(e, Expr::Var(v) if v.slot == r.slot && v.size == r.size && v.offset == r.offset),
                _ => true,
            });
            removed += before - b.stmts.len();
        }
    }
    notes.push(format!("removed {removed} nop/self-copy statements"));
}

fn opaque_pass(funcs: &mut Vec<IRFunction>, notes: &mut Vec<String>) {
    let mut folded = 0usize;
    for f in funcs.iter_mut() {
        for b in f.blocks.values_mut() {
            for s in &mut b.stmts {
                flow::simplify_stmt(s);
            }
            if let Term::Branch(c, t, fl) = &mut b.term {
                *c = flow::simplify(c);
                if let Some(v) = c.as_imm() {
                    let target = if v != 0 { *t } else { *fl };
                    b.term = Term::Goto(target);
                    folded += 1;
                }
            }
        }
    }
    notes.push(format!("folded {folded} constant/opaque branches"));
}

fn constprop_pass(funcs: &mut Vec<IRFunction>, notes: &mut Vec<String>) {
    let mut folded = 0usize;
    for f in funcs.iter_mut() {
        for _ in 0..3 {
            flow::simplify_function(f);
            let before = count_branches(f);
            flow::propagate(f, true);
            let after = count_branches(f);
            folded += before - after;
        }
        flow::clean_flow(f);
        flow::dead_code(f);
    }
    notes.push(format!("folded {folded} branches via constant propagation"));
}

fn count_branches(f: &IRFunction) -> usize {
    f.blocks
        .values()
        .filter(|b| matches!(b.term, Term::Branch(_, _, _)))
        .count()
}

fn threads_pass(funcs: &mut Vec<IRFunction>, notes: &mut Vec<String>) {
    let mut redirected = 0usize;
    for f in funcs.iter_mut() {
        for _ in 0..4 {
            let mut redir: HashMap<u64, u64> = HashMap::new();
            let addrs: Vec<u64> = f.blocks.keys().copied().collect();
            for a in &addrs {
                let b = &f.blocks[a];
                if !b.stmts.iter().all(|s| matches!(s, Stmt::Nop)) {
                    continue;
                }
                let target = match &b.term {
                    Term::Goto(t) => Some(*t),
                    Term::Fall(t) => Some(*t),
                    _ => None,
                };
                if let Some(t) = target {
                    if t != *a && f.blocks.contains_key(&t) {
                        redir.insert(*a, t);
                    }
                }
            }
            if redir.is_empty() {
                break;
            }
            let mut pass_redirects = 0usize;
            for b in f.blocks.values_mut() {
                match &mut b.term {
                    Term::Goto(t) => {
                        let nt = resolve_chain(*t, &redir);
                        if nt != *t {
                            *t = nt;
                            pass_redirects += 1;
                        }
                    }
                    Term::Fall(t) => {
                        let nt = resolve_chain(*t, &redir);
                        if nt != *t {
                            *t = nt;
                            pass_redirects += 1;
                        }
                    }
                    Term::Branch(_c, t, fl) => {
                        let nt = resolve_chain(*t, &redir);
                        let nf = resolve_chain(*fl, &redir);
                        if nt != *t || nf != *fl {
                            *t = nt;
                            *fl = nf;
                            pass_redirects += 1;
                        }
                    }
                    _ => {}
                }
            }
            redirected += pass_redirects;
            flow::clean_flow(f);
            if pass_redirects == 0 {
                break;
            }
        }
        flow::dead_code(f);
    }
    notes.push(format!("threaded {redirected} jumps through empty blocks"));
}

fn resolve_chain(mut t: u64, redir: &HashMap<u64, u64>) -> u64 {
    for _ in 0..8 {
        match redir.get(&t) {
            Some(next) if *next != t => t = *next,
            _ => break,
        }
    }
    t
}

fn unflat_pass(funcs: &mut Vec<IRFunction>, notes: &mut Vec<String>) {
    let mut rewired = 0usize;
    for f in funcs.iter_mut() {
        let state_slot = find_state_slot(f);
        let slot = match state_slot {
            Some(s) => s,
            None => continue,
        };
        let mut case_map: HashMap<i64, u64> = HashMap::new();
        let mut dispatcher: Option<u64> = None;
        for (addr, b) in &f.blocks {
            if let Term::Switch(idx, cases, def) = &b.term {
                if term_reads_slot(idx, slot) {
                    for (v, t) in cases {
                        case_map.entry(*v).or_insert(*t);
                    }
                    if let Some(d) = def {
                        case_map.entry(i64::MIN).or_insert(*d);
                    }
                    dispatcher = Some(*addr);
                }
            }
        }
        if dispatcher.is_none() {
            for (addr, b) in &f.blocks {
                if let Term::Branch(_c, t, fl) = &b.term {
                    let mut m = HashMap::new();
                    if collect_cmp_chain(f, *addr, slot, &mut m, &mut HashSet::new(), 0) {
                        for (k, v) in m {
                            case_map.entry(k).or_insert(v);
                        }
                        dispatcher = Some(*addr);
                        let _ = (t, fl);
                        break;
                    }
                }
            }
        }
        let d = match dispatcher {
            Some(d) => d,
            None => continue,
        };
        let mut edges: Vec<(u64, u64, u64)> = Vec::new();
        for (addr, b) in &f.blocks {
            if *addr == d {
                continue;
            }
            let mut last_const: Option<i64> = None;
            for s in &b.stmts {
                if let Stmt::Set(r, Expr::Imm(v, _)) = s {
                    if r.slot == slot {
                        last_const = Some(*v);
                    }
                }
            }
            if let Some(c) = last_const {
                let targets = term_targets(&b.term);
                for t in targets {
                    if reaches(f, t, d, 8) {
                        if let Some(dest) = case_map.get(&c) {
                            edges.push((*addr, t, *dest));
                        }
                    }
                }
            }
        }
        for (from, old, new) in edges {
            let b = f.blocks.get_mut(&from).unwrap();
            let before = term_targets(&b.term);
            if !before.contains(&old) {
                continue;
            }
            b.term = match &b.term {
                Term::Goto(t) if *t == old => Term::Goto(new),
                Term::Fall(t) if *t == old => Term::Fall(new),
                Term::Branch(c, t, fl) => {
                    if *t == old && *fl == old {
                        Term::Goto(new)
                    } else if *t == old {
                        Term::Branch(c.clone(), new, *fl)
                    } else {
                        Term::Branch(c.clone(), *t, new)
                    }
                }
                other => other.clone(),
            };
            rewired += 1;
        }
        flow::clean_flow(f);
        flow::dead_code(f);
    }
    notes.push(format!("rewired {rewired} dispatcher edges"));
}

fn term_targets(t: &Term) -> Vec<u64> {
    let blk = IRBlock {
        addr: 0,
        stmts: Vec::new(),
        term: t.clone(),
    };
    flow::successors(&blk)
}

fn term_reads_slot(e: &Expr, slot: u8) -> bool {
    match e {
        Expr::Var(r) => r.slot == slot,
        Expr::Load(a, _) => term_reads_slot(a, slot),
        Expr::Bin(_, a, b, _) => term_reads_slot(a, slot) || term_reads_slot(b, slot),
        Expr::Un(_, a, _) => term_reads_slot(a, slot),
        Expr::Cast { e: a, .. } => term_reads_slot(a, slot),
        Expr::Cond { a, b, .. } => term_reads_slot(a, slot) || term_reads_slot(b, slot),
        _ => false,
    }
}

fn collect_cmp_chain(
    f: &IRFunction,
    addr: u64,
    slot: u8,
    map: &mut HashMap<i64, u64>,
    visited: &mut HashSet<u64>,
    depth: usize,
) -> bool {
    if depth > 24 || visited.contains(&addr) || !f.blocks.contains_key(&addr) {
        return false;
    }
    visited.insert(addr);
    let b = &f.blocks[&addr];
    match &b.term {
        Term::Switch(idx, cases, def) => {
            if term_reads_slot(idx, slot) {
                for (v, t) in cases {
                    map.insert(*v, *t);
                }
                if let Some(d) = def {
                    map.insert(i64::MIN, *d);
                }
                return map.len() >= 3;
            }
            false
        }
        Term::Branch(c, t, fl) => {
            if let Expr::Cond { c: cc, a, b: bb } = c {
                if let (Expr::Var(r), Expr::Imm(v, _)) = (&**a, &**bb) {
                    if r.slot == slot {
                        match cc {
                            crate::core::Cond::E => {
                                map.insert(*v, *t);
                                return collect_cmp_chain(f, *fl, slot, map, visited, depth + 1);
                            }
                            crate::core::Cond::Ne => {
                                map.insert(*v, *fl);
                                return collect_cmp_chain(f, *t, slot, map, visited, depth + 1);
                            }
                            _ => return false,
                        }
                    }
                }
            }
            false
        }
        Term::Goto(t) => collect_cmp_chain(f, *t, slot, map, visited, depth + 1),
        Term::Fall(t) => collect_cmp_chain(f, *t, slot, map, visited, depth + 1),
        _ => false,
    }
}

fn reaches(f: &IRFunction, from: u64, to: u64, depth: usize) -> bool {
    if from == to {
        return true;
    }
    if depth == 0 || !f.blocks.contains_key(&from) {
        return false;
    }
    for t in flow::successors(&f.blocks[&from]) {
        if reaches(f, t, to, depth - 1) {
            return true;
        }
    }
    false
}

fn find_state_slot(f: &IRFunction) -> Option<u8> {
    let mut counts: HashMap<u8, usize> = HashMap::new();
    for b in f.blocks.values() {
        for s in &b.stmts {
            if let Stmt::Set(r, Expr::Imm(_, _)) = s {
                if r.slot < 16 && !r.is_flag() {
                    *counts.entry(r.slot).or_insert(0) += 1;
                }
            }
        }
    }
    counts
        .into_iter()
        .filter(|(_, c)| *c >= 3)
        .max_by_key(|(_, c)| *c)
        .map(|(s, _)| s)
}

fn strings_pass(bin: &Binary, funcs: &[IRFunction], notes: &mut Vec<String>) {
    let mut candidates: Vec<(u32, usize, u64, u16, String)> = Vec::new();
    for s in &bin.sections {
        if s.flags.w || s.bytes.is_empty() {
            continue;
        }
        let mut reported: Vec<(usize, usize)> = Vec::new();
        for key in 1u16..=255 {
            let mut i = 0usize;
            let bytes = &s.bytes;
            while i < bytes.len() {
                let c = bytes[i] ^ key as u8;
                if !(0x20..0x7f).contains(&c) {
                    i += 1;
                    continue;
                }
                let start = i;
                let mut j = i;
                let mut gaps = 0;
                while j < bytes.len() {
                    let d = bytes[j] ^ key as u8;
                    if (0x20..0x7f).contains(&d) {
                        j += 1;
                    } else if bytes[j] as u16 == key {
                        break;
                    } else if gaps == 0
                        && j + 1 < bytes.len()
                        && (0x20..0x7f).contains(&(bytes[j + 1] ^ key as u8))
                    {
                        gaps += 1;
                        j += 1;
                    } else {
                        break;
                    }
                }
                let len = j - start;
                let decoded: String = bytes[start..j]
                    .iter()
                    .map(|b| {
                        let c = (*b ^ key as u8) as char;
                        if (c as u32) < 0x20 {
                            '_'
                        } else {
                            c
                        }
                    })
                    .collect();
                let score = decoded
                    .chars()
                    .filter(|c| {
                        c.is_ascii_alphanumeric()
                            || matches!(
                                c,
                                ' ' | '_'
                                    | '.'
                                    | '-'
                                    | '!'
                                    | '{'
                                    | '}'
                                    | '['
                                    | ']'
                                    | '/'
                                    | ':'
                                    | ','
                                    | '='
                                    | '+'
                                    | '*'
                            )
                    })
                    .count();
                let has_zero = bytes[start..j].iter().any(|b| *b == 0);
                let unique = decoded
                    .chars()
                    .collect::<std::collections::HashSet<_>>()
                    .len();
                let nul_terminated = j == bytes.len() || bytes[j] as u16 == key;
                let overlaps = reported.iter().any(|(a, b)| start < *b && *a < j);
                if len >= 8
                    && score * 20 >= len * 17
                    && !has_zero
                    && unique * 2 >= len
                    && nul_terminated
                    && !overlaps
                {
                    candidates.push((
                        (score * 1000 / len.max(1)) as u32,
                        len,
                        s.va + start as u64,
                        key,
                        decoded,
                    ));
                    reported.push((start, j));
                    i = j;
                } else {
                    i = start + 1;
                }
            }
        }
    }
    candidates.sort_by(|a, b| b.0.cmp(&a.0).then(b.1.cmp(&a.1)));
    let total = candidates.len();
    for (score, _, addr, key, text) in candidates.into_iter().take(24) {
        notes.push(format!(
            "xor string at {addr:#x} key={key:#x} score={}: {:?}",
            score as f64 / 1000.0,
            text
        ));
    }
    let mut stack_strings = 0usize;
    for f in funcs {
        for b in f.blocks.values() {
            let mut slots: BTreeMap<i64, u8> = BTreeMap::new();
            for st in &b.stmts {
                if let Stmt::Store(addr, size, val) = st {
                    if let Some(off) = stack_offset(addr) {
                        if let Some(v) = val.as_imm() {
                            for k in 0..*size as i64 {
                                let byte = ((v >> (k * 8)) & 0xff) as u8;
                                slots.insert(off + k, byte);
                            }
                        }
                    }
                }
            }
            if slots.len() >= 4 {
                let mut text = String::new();
                let mut last: Option<i64> = None;
                for (off, byte) in &slots {
                    if let Some(l) = last {
                        if *off != l + 1 {
                            text.clear();
                            break;
                        }
                    }
                    if (0x20..0x7f).contains(byte) {
                        text.push(*byte as char);
                    } else if *byte == 0 {
                        break;
                    } else {
                        text.clear();
                        break;
                    }
                    last = Some(*off);
                }
                if text.len() >= 4 {
                    notes.push(format!(
                        "stack string in sub_{:x} at {:#x}: {:?}",
                        f.addr,
                        slots.keys().next().unwrap(),
                        text
                    ));
                    stack_strings += 1;
                }
            }
        }
    }
    let suppressed = total.saturating_sub(24);
    notes.push(format!(
        "found {total} xor-encoded strings (showing top 24, {suppressed} suppressed), {stack_strings} stack strings"
    ));
}

fn stack_offset(e: &Expr) -> Option<i64> {
    match e {
        Expr::Var(r) => {
            if r.size == 8 && (r.slot == 4 || r.slot == 5) {
                Some(0)
            } else {
                None
            }
        }
        Expr::Bin(BinOp::Add, a, b, _) => {
            let sa = stack_offset(a)?;
            let sb = b.as_imm()?;
            Some(sa.wrapping_add(sb))
        }
        Expr::Bin(BinOp::Sub, a, b, _) => {
            let sa = stack_offset(a)?;
            let sb = b.as_imm()?;
            Some(sa.wrapping_sub(sb))
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::core::Reg;
    use crate::loader::raw;

    #[test]
    fn xor_strings_found() {
        let secret = b"flag{test_secret}";
        let mut data: Vec<u8> = Vec::new();
        data.extend_from_slice(&[0u8; 16]);
        for b in secret.iter() {
            data.push(b ^ 0x5a);
        }
        data.push(0x5a);
        data.extend_from_slice(&[0u8; 16]);
        let bin = raw::parse(&data, 0x1000).unwrap();
        let mut notes = Vec::new();
        strings_pass(&bin, &[], &mut notes);
        assert!(
            notes.iter().any(|n| n.contains("flag{test_secret}")),
            "{notes:?}"
        );
    }

    #[test]
    fn clean_binary_has_no_xor_strings() {
        let mut data: Vec<u8> = Vec::new();
        data.extend_from_slice(b"just a plain string in here");
        data.extend_from_slice(&[0u8; 32]);
        let bin = raw::parse(&data, 0x1000).unwrap();
        let mut notes = Vec::new();
        strings_pass(&bin, &[], &mut notes);
        assert!(
            notes.iter().all(|n| !n.contains("just a plain")),
            "{notes:?}"
        );
    }

    #[test]
    fn junk_pass_removes_self_copies() {
        let mut f = IRFunction {
            addr: 0x1000,
            name: None,
            blocks: BTreeMap::new(),
            has_indirect: false,
            has_ret: true,
        };
        f.blocks.insert(
            0x1000,
            IRBlock {
                addr: 0x1000,
                stmts: vec![
                    Stmt::Set(Reg::new(0, 4), Expr::var(Reg::new(0, 4))),
                    Stmt::Set(Reg::new(1, 8), Expr::imm(5, 8)),
                    Stmt::Nop,
                ],
                term: Term::Ret(None),
            },
        );
        let mut funcs = vec![f];
        let mut notes = Vec::new();
        junk_pass(&mut funcs, &mut notes);
        let kept = funcs[0].blocks[&0x1000].stmts.len();
        assert_eq!(kept, 1);
        assert!(notes[0].contains("2"));
    }

    #[test]
    fn parse_passes_default_and_filter() {
        let all = parse_passes(None);
        assert_eq!(all.len(), ALL_PASSES.len());
        assert!(all.contains(&"junk".to_string()));
        let sel = parse_passes(Some("junk, strings"));
        assert_eq!(sel, vec!["junk".to_string(), "strings".to_string()]);
        let bad = parse_passes(Some("bogus"));
        assert!(bad.is_empty());
    }
}
