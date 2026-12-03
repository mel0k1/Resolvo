use crate::analysis::Program;
use crate::core::{insn_bytes_hex, Insn};
use crate::loader::Binary;
use iced_x86::{Decoder, DecoderOptions, Formatter, IntelFormatter};

pub fn iced_text(addr: u64, bytes: &[u8]) -> String {
    let mut decoder = Decoder::with_ip(64, bytes, addr, DecoderOptions::NONE);
    let insn = decoder.decode();
    let mut formatter = IntelFormatter::new();
    let mut out = String::new();
    formatter.format(&insn, &mut out);
    out
}

pub fn json_escape(s: &str) -> String {
    let mut out = String::new();
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out
}

pub fn asm_listing(bin: &Binary, prog: &Program) -> String {
    let mut out = String::new();
    for f in &prog.funcs {
        let name = f
            .name
            .clone()
            .unwrap_or_else(|| format!("sub_{:x}", f.addr));
        out.push_str(&format!("{name}:\n"));
        for b in f.blocks.values() {
            for i in &b.insns {
                out.push_str(&format_insn_line(bin, i, &f.blocks));
            }
            let succ: Vec<String> = b
                .succs
                .iter()
                .map(|(k, t)| format!("{} 0x{t:x}", edge_name(*k)))
                .collect();
            if !succ.is_empty() {
                out.push_str(&format!("      ; -> {}\n", succ.join(", ")));
            }
            if !b.switch_targets.is_empty() {
                out.push_str(&format!(
                    "      ; switch table 0x{:x} ({} cases):\n",
                    b.table_base,
                    b.switch_targets.len()
                ));
                for (i, t) in b.switch_targets.iter().enumerate() {
                    out.push_str(&format!("      ;   {i} -> 0x{t:x}\n"));
                }
            }
        }
        out.push('\n');
    }
    out
}

fn edge_name(e: crate::analysis::EdgeKind) -> &'static str {
    match e {
        crate::analysis::EdgeKind::Fall => "fall",
        crate::analysis::EdgeKind::Branch => "branch",
        crate::analysis::EdgeKind::Jump => "jump",
    }
}

fn format_insn_line(
    bin: &Binary,
    i: &Insn,
    _blocks: &std::collections::BTreeMap<u64, crate::analysis::Block>,
) -> String {
    let raw = bin.read(i.addr, i.len as usize);
    let bytes = match &raw {
        Some(b) => insn_bytes_hex(b),
        None => "?".to_string(),
    };
    let text = match &raw {
        Some(b) => iced_text(i.addr, b),
        None => i.to_string(),
    };
    let mut line = format!("{:8x}: {:<24} {}\n", i.addr, bytes, text);
    if let Some(t) = i.direct_target() {
        if let Some(name) = bin.name_of(t) {
            line = format!("{:8x}: {:<24} {} ; {name}\n", i.addr, bytes, text);
        }
    }
    line
}

pub struct JsonValue {
    pub text: String,
}

pub fn json_disasm(bin: &Binary, prog: &Program) -> String {
    let mut out = String::new();
    out.push_str("{\n");
    out.push_str(&format!(
        "  \"format\": \"{}\",\n",
        json_escape(&format_name(bin))
    ));
    out.push_str(&format!("  \"base\": \"0x{:x}\",\n", bin.base));
    out.push_str(&format!("  \"entry\": \"0x{:x}\",\n", bin.entry));
    out.push_str("  \"functions\": [\n");
    for (fi, f) in prog.funcs.iter().enumerate() {
        let name = f
            .name
            .clone()
            .unwrap_or_else(|| format!("sub_{:x}", f.addr));
        out.push_str(&format!(
            "    {{\"name\": \"{}\", \"addr\": \"0x{:x}\", \"blocks\": [\n",
            json_escape(&name),
            f.addr
        ));
        for (bi, b) in f.blocks.values().enumerate() {
            out.push_str(&format!(
                "      {{\"addr\": \"0x{:x}\", \"insns\": [\n",
                b.addr
            ));
            for (ii, i) in b.insns.iter().enumerate() {
                let bytes = bin
                    .read(i.addr, i.len as usize)
                    .map(|r| insn_bytes_hex(&r))
                    .unwrap_or_default();
                out.push_str(&format!(
                    "        {{\"addr\": \"0x{:x}\", \"len\": {}, \"bytes\": \"{}\", \"text\": \"{}\"}}{}\n",
                    i.addr,
                    i.len,
                    json_escape(&bytes),
                    json_escape(&i.to_string()),
                    if ii + 1 < b.insns.len() { "," } else { "" }
                ));
            }
            out.push_str("      ]");
            let succs: Vec<String> = b
                .succs
                .iter()
                .map(|(_, t)| format!("\"0x{t:x}\""))
                .collect();
            if !b.switch_targets.is_empty() {
                let targets: Vec<String> = b
                    .switch_targets
                    .iter()
                    .map(|t| format!("\"0x{t:x}\""))
                    .collect();
                out.push_str(&format!(
                    ",\n      \"switch_targets\": [{}]",
                    targets.join(", ")
                ));
                out.push_str(&format!(
                    ",\n      \"table_base\": \"0x{:x}\"",
                    b.table_base
                ));
            }
            out.push_str(&format!(",\n      \"succs\": [{}]\n", succs.join(", ")));
            out.push_str(if bi + 1 < f.blocks.len() {
                "      },\n"
            } else {
                "      }\n"
            });
        }
        out.push_str("    ]}");
        out.push_str(if fi + 1 < prog.funcs.len() {
            ",\n"
        } else {
            "\n"
        });
    }
    out.push_str("  ],\n");
    let mut switches = String::new();
    let mut first = true;
    for f in prog.funcs.iter() {
        for b in f.blocks.values() {
            if b.switch_targets.is_empty() {
                continue;
            }
            let targets: Vec<String> = b
                .switch_targets
                .iter()
                .map(|t| format!("\"0x{t:x}\""))
                .collect();
            let name = f
                .name
                .clone()
                .unwrap_or_else(|| format!("sub_{:x}", f.addr));
            let comma = if first {
                first = false;
                ""
            } else {
                ","
            };
            switches.push_str(&format!(
                "{}\n    {{\"function\": \"{}\", \"block\": \"0x{:x}\", \"table\": \"0x{:x}\", \"entries\": {}, \"targets\": [{}]}}",
                comma,
                json_escape(&name),
                b.addr,
                b.table_base,
                b.switch_targets.len(),
                targets.join(", ")
            ));
        }
    }
    if first {
        out.push_str("  \"switches\": []\n}\n");
    } else {
        out.push_str("  \"switches\": [");
        out.push_str(&switches);
        out.push_str("\n  ]\n}\n");
    }
    out
}

pub fn json_report(report: &crate::deobf::PassReport) -> String {
    let mut out = String::new();
    out.push_str("{\n  \"passes\": [\n");
    for (i, p) in report.passes.iter().enumerate() {
        out.push_str(&format!(
            "    {{\"name\": \"{}\", \"notes\": [",
            json_escape(&p.name)
        ));
        for (j, n) in p.notes.iter().enumerate() {
            out.push_str(&format!("\"{}\"", json_escape(n)));
            if j + 1 < p.notes.len() {
                out.push_str(", ");
            }
        }
        out.push_str("]}");
        if i + 1 < report.passes.len() {
            out.push(',');
        }
        out.push('\n');
    }
    out.push_str("  ]\n}\n");
    out
}

pub fn format_name(bin: &Binary) -> String {
    match bin.format {
        crate::loader::Format::Pe => "pe32+".into(),
        crate::loader::Format::Elf => "elf64".into(),
        crate::loader::Format::Raw => "raw".into(),
    }
}

pub fn info_text(bin: &Binary) -> String {
    let mut out = String::new();
    out.push_str(&format!("format: {}\n", format_name(bin)));
    out.push_str(&format!("base: 0x{:x}\n", bin.base));
    out.push_str(&format!("entry: 0x{:x}\n", bin.entry));
    out.push_str(&format!("sections: {}\n", bin.sections.len()));
    for s in &bin.sections {
        out.push_str(&format!(
            "  {:<10} va=0x{:x} size={:<8} rwx={}{}/{}\n",
            s.name,
            s.va,
            s.vsize,
            if s.flags.r { "r" } else { "-" },
            if s.flags.w { "w" } else { "-" },
            if s.flags.x { "x" } else { "-" },
        ));
    }
    out.push_str(&format!("symbols: {}\n", bin.symbols.len()));
    for s in bin.symbols.iter().take(64) {
        out.push_str(&format!(
            "  0x{:x} {} ({})\n",
            s.addr,
            s.name,
            match s.kind {
                crate::loader::SymKind::Func => "func",
                crate::loader::SymKind::Object => "obj",
                crate::loader::SymKind::Other => "other",
                crate::loader::SymKind::Import => "imp",
            }
        ));
    }
    out
}

pub fn report_text(report: &crate::deobf::PassReport) -> String {
    let mut out = String::new();
    for p in &report.passes {
        out.push_str(&format!("== {} ==\n", p.name));
        for n in &p.notes {
            out.push_str(&format!("  {n}\n"));
        }
    }
    out
}

pub fn diff_text(diffs: &[crate::deobf::FuncDiff]) -> String {
    if diffs.is_empty() {
        return "diff: no functions changed by passes\n".to_string();
    }
    let mut s = String::from("diff: functions changed by passes\n");
    s.push_str("  function          blocks      stmts     branches\n");
    for d in diffs {
        let name = d
            .name
            .clone()
            .unwrap_or_else(|| format!("sub_{:x}", d.addr));
        s.push_str(&format!(
            "  {:<16} {:>4}->{:<4} {:>5}->{:<5} {:>4}->{:<4}\n",
            name,
            d.blocks_before,
            d.blocks_after,
            d.stmts_before,
            d.stmts_after,
            d.branches_before,
            d.branches_after
        ));
    }
    s
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::analysis::explore;
    use crate::loader::raw;

    #[test]
    fn switch_table_printed_in_text_listing() {
        let base = 0x3000u64;
        let mut code: Vec<u8> = Vec::new();
        code.extend_from_slice(&[0xff, 0x24, 0xc5]);
        let table_addr = base + 0x100;
        code.extend_from_slice(&(table_addr as u32).to_le_bytes());
        let mut table = Vec::new();
        let cases = [0x4000u64, 0x4010, 0x4020];
        for c in cases {
            table.extend_from_slice(&c.to_le_bytes());
        }
        table.push(0);
        let mut bin_bytes = code;
        while bin_bytes.len() < 0x100 {
            bin_bytes.push(0xcc);
        }
        bin_bytes.extend_from_slice(&table);
        while bin_bytes.len() < 0x1030 {
            bin_bytes.push(0xcc);
        }
        let mut case_code = Vec::new();
        for _ in 0..3 {
            case_code.push(0xc3);
            case_code.extend_from_slice(&[0xcc; 0xf]);
        }
        bin_bytes.extend_from_slice(&case_code);
        let bin = raw::parse(&bin_bytes, base).unwrap();
        let prog = explore(&bin);
        let text = asm_listing(&bin, &prog);
        assert!(
            text.contains(&format!("; switch table 0x{table_addr:x} (3 cases):")),
            "{text}"
        );
        assert!(text.contains(";   0 -> 0x4000"), "{text}");
        assert!(text.contains(";   1 -> 0x4010"), "{text}");
        assert!(text.contains(";   2 -> 0x4020"), "{text}");
    }
}
