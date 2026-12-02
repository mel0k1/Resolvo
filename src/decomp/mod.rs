pub mod emit;
pub mod flow;
pub mod structure;
pub mod types;

use crate::analysis::explore;
use crate::ir::{lift_function, IRFunction};
use crate::loader::Binary;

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

pub fn decompile_bin(bin: &Binary) -> String {
    let prog = explore(bin);
    let mut funcs: Vec<IRFunction> = prog.funcs.iter().map(lift_function).collect();
    for f in &mut funcs {
        f.has_ret = types::signature(f).ret;
        run_passes(f);
    }
    let mut out = String::new();
    out.push_str("#include <stdint.h>\n\n");
    for f in &funcs {
        out.push_str(&emit::emit_function(bin, f));
        out.push('\n');
    }
    out
}

pub fn decompile(bin: &Binary, funcs: Vec<IRFunction>, opts: &DecompOptions) -> String {
    let _ = opts;
    let mut out = String::new();
    out.push_str("#include <stdint.h>\n\n");
    for f in &funcs {
        out.push_str(&emit::emit_function(bin, f));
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
        let code = [
            0xb8, 0x05, 0x00, 0x00, 0x00,
            0x83, 0xc0, 0x03,
            0xc3,
        ];
        let c = decomp(&code, base);
        assert!(c.contains("uint64_t sub_10000()"), "{c}");
        assert!(c.contains("return 8;"), "{c}");
        assert!(!c.contains("(bad)"), "{c}");
    }

    #[test]
    fn branch_becomes_if() {
        let base = 0x20000u64;
        let code = [
            0x83, 0xf8, 0x05,
            0x74, 0x05,
            0xb8, 0x01, 0x00, 0x00, 0x00,
            0xc3,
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
            0xb9, 0x03, 0x00, 0x00, 0x00,
            0x83, 0xe9, 0x01,
            0x75, 0xfb,
            0xc3,
        ];
        let c = decomp(&code, base);
        assert!(c.contains("while (true)"), "{c}");
        assert!(c.contains("break;"), "{c}");
        assert!(c.contains("return;"), "{c}");
    }

    #[test]
    fn void_function_returns_nothing() {
        let base = 0x40000u64;
        let code = [
            0x55,
            0x48, 0x89, 0xe5,
            0x5d,
            0xc3,
        ];
        let c = decomp(&code, base);
        assert!(c.contains("void sub_40000()"), "{c}");
        assert!(c.contains("return;"), "{c}");
    }

    #[test]
    fn arg_register_detected() {
        let base = 0x50000u64;
        let code = [
            0x89, 0xf8,
            0x01, 0xc8,
            0xc3,
        ];
        let c = decomp(&code, base);
        assert!(c.contains("uint32_t rdi"), "{c}");
        assert!(c.contains("uint32_t rcx"), "{c}");
        assert!(c.contains("uint64_t sub_50000(uint32_t rdi, uint32_t rcx)"), "{c}");
    }

    #[test]
    fn pointer_arg_detected_through_copy() {
        let base = 0x51000u64;
        let code = [
            0x48, 0x89, 0xf8,
            0x48, 0x8b, 0x00,
            0xc3,
        ];
        let c = decomp(&code, base);
        assert!(c.contains("char *rdi"), "{c}");
        assert!(c.contains("uint64_t sub_51000(char *rdi)"), "{c}");
    }

    #[test]
    fn memory_ops_render_as_pointers() {
        let base = 0x60000u64;
        let code = [
            0x48, 0x8b, 0x45, 0x00,
            0x48, 0x89, 0x45, 0xf8,
            0xc3,
        ];
        let c = decomp(&code, base);
        assert!(c.contains("*(uint64_t *)"), "{c}");
    }
}
