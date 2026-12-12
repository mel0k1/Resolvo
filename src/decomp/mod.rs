pub mod emit;
pub mod ext;
pub mod flow;
pub mod structs;
pub mod structure;
pub mod types;

use crate::analysis::explore;
use crate::ir::{lift_function, IRFunction, Stmt};
use crate::loader::Binary;
use std::collections::{BTreeSet, HashMap, HashSet};

pub struct DecompOptions {
    pub deobf: bool,
    pub func_filter: Option<String>,
}

impl Default for DecompOptions {
    fn default() -> Self {
        DecompOptions {
            deobf: true,
            func_filter: None,
        }
    }
}

pub fn run_passes(f: &mut IRFunction) {
    for _i in 0..2 {
        flow::simplify_function(f);
        flow::propagate(f, false);
        flow::clean_flow(f);
        flow::dead_code(f);
    }
    flow::simplify_function(f);
    flow::propagate(f, true);
    flow::clean_flow(f);
    flow::dead_code(f);
}

pub fn string_literals(bin: &Binary) -> HashMap<u64, String> {
    let mut out = HashMap::new();
    for sec in &bin.sections {
        if !sec.flags.r {
            continue;
        }
        let bytes = &sec.bytes;
        let mut run: Option<usize> = None;
        for (i, b) in bytes.iter().enumerate() {
            let printable = (0x20..=0x7e).contains(b);
            if printable {
                if run.is_none() {
                    run = Some(i);
                }
                continue;
            }
            if let Some(s) = run {
                if *b == 0 && i - s >= 3 && i - s <= 4096 {
                    let text = String::from_utf8_lossy(&bytes[s..i]).to_string();
                    out.insert(sec.va + s as u64, text);
                    if out.len() >= 4096 {
                        return out;
                    }
                }
                run = None;
            }
        }
    }
    out
}

pub fn build_call_ctx(bin: &Binary, funcs: &[IRFunction]) -> emit::CallCtx {
    let mut sigs = HashMap::new();
    for f in funcs {
        let mut s = types::signature(f);
        s.ret = f.has_ret;
        sigs.insert(f.addr, s);
    }
    let strings = string_literals(bin);
    emit::CallCtx { sigs, strings }
}

fn prototypes(bin: &Binary, funcs: &[IRFunction], ctx: &emit::CallCtx) -> String {
    let mut names: HashMap<u64, String> = HashMap::new();
    for s in &bin.symbols {
        names.insert(s.addr, s.name.clone());
    }
    let mut refs: HashSet<u64> = HashSet::new();
    for f in funcs {
        for b in f.blocks.values() {
            for s in &b.stmts {
                if let Stmt::Call(Some(t), None) = s {
                    refs.insert(*t);
                }
            }
        }
    }
    let mut lines: BTreeSet<String> = BTreeSet::new();
    emit::with_sigs(&ctx.sigs, || {
        for t in refs {
            if let Some((name, cs)) = emit::call_info(&names, t) {
                lines.insert(emit::call_proto_text(&cs, &name));
            }
        }
    });
    let mut out = String::new();
    for l in lines {
        out.push_str(&l);
        out.push('\n');
    }
    if !out.is_empty() {
        out.push('\n');
    }
    out
}

pub fn decompile_bin(bin: &Binary) -> String {
    let prog = explore(bin);
    let mut funcs: Vec<IRFunction> = prog.funcs.iter().map(lift_function).collect();
    let mut names: HashMap<u64, String> = HashMap::new();
    for s in &bin.symbols {
        names.insert(s.addr, s.name.clone());
    }
    for f in &mut funcs {
        f.has_ret = types::signature(f).ret;
        types::ret_with_ext_calls(f, &names);
        run_passes(f);
    }
    let ctx = build_call_ctx(bin, &funcs);
    let mut out = String::new();
    out.push_str("#include <stdint.h>\n\n");
    out.push_str(&prototypes(bin, &funcs, &ctx));
    for f in &funcs {
        out.push_str(&emit::emit_function(bin, f, &ctx));
        out.push('\n');
    }
    out
}

pub fn decompile(bin: &Binary, funcs: Vec<IRFunction>, opts: &DecompOptions) -> String {
    let _ = opts;
    let ctx = build_call_ctx(bin, &funcs);
    let mut out = String::new();
    out.push_str("#include <stdint.h>\n\n");
    out.push_str(&prototypes(bin, &funcs, &ctx));
    for f in &funcs {
        out.push_str(&emit::emit_function(bin, f, &ctx));
        out.push('\n');
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::loader::raw;

    fn decomp(code: &[u8], base: u64) -> String {
        let bin = raw::parse(code, base).unwrap();
        decompile_bin(&bin)
    }

    #[test]
    fn straight_line_folds_constants() {
        let base = 0x10000u64;
        let code = [0xb8, 0x05, 0x00, 0x00, 0x00, 0x83, 0xc0, 0x03, 0xc3];
        let c = decomp(&code, base);
        assert!(c.contains("uint64_t sub_10000()"), "{c}");
        assert!(c.contains("return 8;"), "{c}");
        assert!(!c.contains("(bad)"), "{c}");
    }

    #[test]
    fn branch_becomes_if() {
        let base = 0x20000u64;
        let code = [
            0x83, 0xf8, 0x05, 0x74, 0x05, 0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3,
        ];
        let c = decomp(&code, base);
        assert!(c.contains("if ("), "{c}");
        assert!(c.contains("!= 0x5") || c.contains("!= 5"), "{c}");
        assert!(c.contains("return rax;"), "{c}");
    }

    #[test]
    fn loop_becomes_while() {
        let base = 0x30000u64;
        let code = [
            0xb9, 0x03, 0x00, 0x00, 0x00, 0x83, 0xe9, 0x01, 0x75, 0xfb, 0xc3,
        ];
        let c = decomp(&code, base);
        assert!(c.contains("while (true)"), "{c}");
        assert!(c.contains("break;"), "{c}");
        assert!(c.contains("return;"), "{c}");
    }

    #[test]
    fn void_function_returns_nothing() {
        let base = 0x40000u64;
        let code = [0x55, 0x48, 0x89, 0xe5, 0x5d, 0xc3];
        let c = decomp(&code, base);
        assert!(c.contains("void sub_40000()"), "{c}");
        assert!(c.contains("return;"), "{c}");
    }

    #[test]
    fn arg_register_detected() {
        let base = 0x50000u64;
        let code = [0x89, 0xf8, 0x01, 0xc8, 0xc3];
        let c = decomp(&code, base);
        assert!(c.contains("uint32_t rdi"), "{c}");
        assert!(c.contains("uint32_t rcx"), "{c}");
        assert!(
            c.contains("uint64_t sub_50000(uint32_t rdi, uint32_t rcx)"),
            "{c}"
        );
    }

    #[test]
    fn pointer_arg_detected_through_copy() {
        let base = 0x51000u64;
        let code = [0x48, 0x89, 0xf8, 0x48, 0x8b, 0x00, 0xc3];
        let c = decomp(&code, base);
        assert!(c.contains("char *rdi"), "{c}");
        assert!(c.contains("uint64_t sub_51000(char *rdi)"), "{c}");
    }

    #[test]
    fn memory_ops_render_as_pointers() {
        let base = 0x60000u64;
        let code = [0x48, 0x8b, 0x45, 0x00, 0x48, 0x89, 0x45, 0xf8, 0xc3];
        let c = decomp(&code, base);
        assert!(c.contains("rax = stk_0;"), "{c}");
        assert!(c.contains("stk_m8 = (rax);"), "{c}");
    }

    #[test]
    fn two_level_switch_renders_cases() {
        let base = 0x3000u64;
        let b_addr = base + 0x20;
        let ot = base + 0x40;
        let mut code: Vec<u8> = Vec::new();
        code.extend_from_slice(&[0x48, 0x8d, 0x14, 0x85, 0x00, 0x00, 0x00, 0x00]);
        let rel1 = (ot as i64 - (base + 15) as i64) as i32;
        code.extend_from_slice(&[0x48, 0x8d, 0x05]);
        code.extend_from_slice(&rel1.to_le_bytes());
        code.extend_from_slice(&[0x8b, 0x04, 0x02]);
        code.extend_from_slice(&[0x48, 0x98]);
        let rel2 = (b_addr as i64 - (base + 27) as i64) as i32;
        code.extend_from_slice(&[0x48, 0x8d, 0x15]);
        code.extend_from_slice(&rel2.to_le_bytes());
        code.extend_from_slice(&[0x48, 0x01, 0xd0]);
        code.extend_from_slice(&[0xff, 0xe0]);
        while code.len() < 0x40 {
            code.push(0xcc);
        }
        for rel in [0i32, 4, 8] {
            code.extend_from_slice(&rel.to_le_bytes());
        }
        code.extend_from_slice(&0x7fff_ffffu32.to_le_bytes());
        while code.len() < 0x80 {
            code.push(0xcc);
        }
        let mut case_code = Vec::new();
        for _ in 0..3 {
            case_code.push(0xc3);
            case_code.extend_from_slice(&[0xcc; 3]);
        }
        code.extend_from_slice(&case_code);
        let bin = raw::parse(&code, base).unwrap();
        let c = decompile_bin(&bin);
        assert!(c.contains("switch ("), "{c}");
        assert!(c.contains("case 0: goto"), "{c}");
        assert!(c.contains("case 2: goto"), "{c}");
    }

    #[test]
    fn string_literals_render_in_output() {
        let base = 0x73000u64;
        let mut code: Vec<u8> = Vec::new();
        let rel = (0x10i64 - 7) as i32;
        code.extend_from_slice(&[0x48, 0x8d, 0x3d]);
        code.extend_from_slice(&rel.to_le_bytes());
        code.extend_from_slice(&[0xe8]);
        let crel = 0x60000i64 - (base + 12) as i64;
        code.extend_from_slice(&(crel as i32).to_le_bytes());
        code.extend_from_slice(&[0xc3]);
        while code.len() < 0x10 {
            code.push(0x90);
        }
        code.extend_from_slice(b"hi there\0");
        let mut bin = raw::parse(&code, base).unwrap();
        bin.symbols.push(crate::loader::Symbol {
            name: "strlen".to_string(),
            addr: 0x60000,
            size: 0,
            kind: crate::loader::SymKind::Import,
        });
        let c = decompile_bin(&bin);
        assert!(c.contains("rdi = \"hi there\";"), "{c}");
        assert!(c.contains("strlen((const char *)rdi)"), "{c}");
    }

    #[test]
    fn extern_call_renders_with_signature() {
        let base = 0x70000u64;
        let mut code: Vec<u8> = Vec::new();
        code.extend_from_slice(&[0x48, 0xc7, 0xc7, 0x05, 0x00, 0x00, 0x00]);
        code.extend_from_slice(&[0xe8]);
        let rel = 0x60000i64 - (base + 12) as i64;
        code.extend_from_slice(&(rel as i32).to_le_bytes());
        code.extend_from_slice(&[0xc3]);
        let mut bin = raw::parse(&code, base).unwrap();
        bin.symbols.push(crate::loader::Symbol {
            name: "strlen".to_string(),
            addr: 0x60000,
            size: 0,
            kind: crate::loader::SymKind::Import,
        });
        let c = decompile_bin(&bin);
        assert!(c.contains("size_t strlen(const char *rdi);"), "{c}");
        assert!(
            c.contains("rax = (size_t)strlen((const char *)rdi);"),
            "{c}"
        );
    }

    #[test]
    fn internal_call_renders_callee_signature() {
        let base = 0x71000u64;
        let helper = base + 0x20;
        let mut code: Vec<u8> = Vec::new();
        code.extend_from_slice(&[0xbf, 0x05, 0x00, 0x00, 0x00]);
        code.extend_from_slice(&[0xe8]);
        let rel = helper as i64 - (base + 10) as i64;
        code.extend_from_slice(&(rel as i32).to_le_bytes());
        code.extend_from_slice(&[0xc3]);
        while code.len() < 0x20 {
            code.push(0xcc);
        }
        code.extend_from_slice(&[0x89, 0xf8, 0xc3]);
        let mut bin = raw::parse(&code, base).unwrap();
        bin.symbols.push(crate::loader::Symbol {
            name: "helper".to_string(),
            addr: helper,
            size: 0,
            kind: crate::loader::SymKind::Func,
        });
        let c = decompile_bin(&bin);
        assert!(c.contains("uint64_t helper(uint32_t rdi);"), "{c}");
        assert!(c.contains("rax = (uint64_t)helper((uint32_t)rdi);"), "{c}");
    }

    #[test]
    fn pointer_arg_fields_become_struct() {
        let base = 0x72000u64;
        let code = [0x48, 0x8b, 0x47, 0x08, 0x8b, 0x17, 0x48, 0x01, 0xd0, 0xc3];
        let c = decomp(&code, base);
        assert!(c.contains("typedef struct {"), "{c}");
        assert!(c.contains("uint32_t f_0;"), "{c}");
        assert!(c.contains("uint64_t f_8;"), "{c}");
        assert!(c.contains("} s_rdi;"), "{c}");
        assert!(c.contains("rax = ((s_rdi *)rdi)->f_8;"), "{c}");
        assert!(c.contains("((s_rdi *)rdi)->f_0"), "{c}");
    }
}
