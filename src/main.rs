use std::collections::BTreeMap;

use resolvo::analysis::explore;
use resolvo::decomp;
use resolvo::deobf;
use resolvo::loader::Binary;
use resolvo::output;
use std::process::exit;

fn usage() -> String {
    "usage: resolvo <info|disasm|decomp|deobf|all> <file> [options]\n\n\
     options:\n  \
     --base <addr>        base address for raw files\n  \
     --start <addr>       disassemble from this address\n  \
     --len <bytes>        disassemble this many bytes\n  \
     --func <name|addr>   decompile a single function\n  \
     --raw                skip deobfuscation passes in decomp\n  \
     --passes <a,b,c>     select deobfuscator passes\n  \
     --diff               show per-function CFG/stmt changes from passes\n  \
     --syscalls-exit      treat every syscall as a no-return terminal\n  \
     --asm                show assembly alongside the deobf report\n  \
     --json               machine-readable output\n  \
     --out <dir>          output directory for all\n\n\
     deobfuscator passes: junk, opaque, constprop, threads, unflat, strings"
        .to_string()
}

struct Args {
    positional: Vec<String>,
    flags: BTreeMap<String, String>,
}

fn parse_args(args: &[String]) -> Result<Args, String> {
    let mut positional = Vec::new();
    let mut flags = BTreeMap::new();
    let mut i = 0;
    while i < args.len() {
        let a = &args[i];
        if a.starts_with("--") {
            let name = a.trim_start_matches('-').to_string();
            if name == "json"
                || name == "raw"
                || name == "asm"
                || name == "diff"
                || name == "syscalls-exit"
            {
                flags.insert(name, String::new());
                i += 1;
            } else if i + 1 < args.len() {
                flags.insert(name, args[i + 1].clone());
                i += 2;
            } else {
                return Err(format!("missing value for {a}"));
            }
        } else {
            positional.push(a.clone());
            i += 1;
        }
    }
    Ok(Args { positional, flags })
}

fn parse_addr(s: &str) -> Result<u64, String> {
    let t = s.trim();
    if let Some(hex) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).map_err(|_| format!("bad address {s}"))
    } else {
        t.parse::<u64>().map_err(|_| format!("bad address {s}"))
    }
}

fn load(file: &str, flags: &BTreeMap<String, String>) -> Binary {
    let base = match flags.get("base") {
        Some(b) => match parse_addr(b) {
            Ok(v) => v,
            Err(e) => {
                eprintln!("{e}");
                exit(2);
            }
        },
        None => 0,
    };
    match Binary::load(file, base) {
        Ok(b) => b,
        Err(e) => {
            eprintln!("error: {e}");
            exit(2);
        }
    }
}

fn explore_or_exit(bin: &Binary, syscalls_exit: bool) -> resolvo::analysis::Program {
    let prog = if syscalls_exit {
        resolvo::analysis::explore_with(bin, true)
    } else {
        explore(bin)
    };
    if prog.funcs.is_empty() {
        eprintln!("error: no functions discovered");
        exit(2);
    }
    prog
}

fn run_info(bin: &Binary) {
    out(&output::info_text(bin));
}

fn run_disasm(bin: &Binary, flags: &BTreeMap<String, String>) {
    if let (Some(start), Some(len)) = (flags.get("start"), flags.get("len")) {
        let s = parse_addr(start).unwrap_or_else(|e| {
            eprintln!("{e}");
            exit(2);
        });
        let l = parse_addr(len).unwrap_or_else(|e| {
            eprintln!("{e}");
            exit(2);
        });
        let mut off = 0u64;
        while off < l {
            let va = s + off;
            let remaining = (l - off) as usize;
            let data = bin.read(va, remaining.min(15)).unwrap_or_default();
            if data.is_empty() {
                break;
            }
            let text = output::iced_text(va, &data);
            let ilen = iced_len(va, &data);
            let bytes = bin
                .read(va, ilen)
                .map(|b| resolvo::core::insn_bytes_hex(&b))
                .unwrap_or_default();
            out(&format!("{:8x}: {:<24} {}\n", va, bytes, text));
            off += ilen as u64;
        }
        return;
    }
    let prog = explore_or_exit(bin, flags.contains_key("syscalls-exit"));
    if flags.contains_key("json") {
        out(&output::json_disasm(bin, &prog));
    } else {
        out(&output::asm_listing(bin, &prog));
    }
}

fn iced_len(addr: u64, bytes: &[u8]) -> usize {
    use iced_x86::{Decoder, DecoderOptions};
    let mut decoder = Decoder::with_ip(64, bytes, addr, DecoderOptions::NONE);
    decoder.decode().len()
}

fn run_decomp(bin: &Binary, flags: &BTreeMap<String, String>) {
    let prog = explore_or_exit(bin, flags.contains_key("syscalls-exit"));
    let mut funcs: Vec<resolvo::ir::IRFunction> =
        prog.funcs.iter().map(resolvo::ir::lift_function).collect();
    let mut sym_names: std::collections::HashMap<u64, String> = std::collections::HashMap::new();
    for s in &bin.symbols {
        sym_names.insert(s.addr, s.name.clone());
    }
    for f in &mut funcs {
        f.has_ret = decomp::types::signature(f).ret;
        decomp::types::ret_with_ext_calls(f, &sym_names);
    }
    if !flags.contains_key("raw") {
        for f in &mut funcs {
            decomp::run_passes(f);
        }
    }
    if let Some(func) = flags.get("func") {
        let target = resolve_func(&funcs, func);
        if let Some(t) = target {
            for f in &funcs {
                if f.addr == t {
                    out(&decomp::decompile(
                        bin,
                        vec![f.clone()],
                        &Default::default(),
                    ));
                    return;
                }
            }
        }
        eprintln!("error: function {func} not found");
        exit(2);
    }
    out(&decomp::decompile(bin, funcs, &Default::default()));
}

fn resolve_func(funcs: &[resolvo::ir::IRFunction], spec: &str) -> Option<u64> {
    if let Ok(a) = parse_addr(spec) {
        if funcs.iter().any(|f| f.addr == a) {
            return Some(a);
        }
    }
    funcs
        .iter()
        .find(|f| f.name.as_deref() == Some(spec))
        .map(|f| f.addr)
}

fn run_deobf(bin: &Binary, flags: &BTreeMap<String, String>) {
    let prog = explore_or_exit(bin, flags.contains_key("syscalls-exit"));
    let passes = deobf::parse_passes(flags.get("passes").map(|s| s.as_str()));
    let (_funcs, report, diffs) = deobf::run_on_program(bin, &prog, &passes);
    if flags.contains_key("json") {
        out(&output::json_report(&report));
        return;
    }
    out(&output::report_text(&report));
    if flags.contains_key("diff") {
        out(&output::diff_text(&diffs));
    }
    if flags.contains_key("asm") {
        out(&output::asm_listing(bin, &prog));
    }
}

fn run_all(bin: &Binary, flags: &BTreeMap<String, String>) {
    let out_dir = flags
        .get("out")
        .cloned()
        .unwrap_or_else(|| "resolvo-out".into());
    if std::fs::create_dir_all(&out_dir).is_err() {
        eprintln!("error: cannot create {out_dir}");
        exit(2);
    }
    let prog = explore_or_exit(bin, flags.contains_key("syscalls-exit"));
    let passes = deobf::parse_passes(None);
    let (mut funcs, report, _diffs) = deobf::run_on_program(bin, &prog, &passes);
    std::fs::write(format!("{out_dir}/info.txt"), output::info_text(bin)).unwrap();
    std::fs::write(
        format!("{out_dir}/disasm.txt"),
        output::asm_listing(bin, &prog),
    )
    .unwrap();
    std::fs::write(
        format!("{out_dir}/disasm.json"),
        output::json_disasm(bin, &prog),
    )
    .unwrap();
    for f in &mut funcs {
        decomp::run_passes(f);
    }
    std::fs::write(
        format!("{out_dir}/decomp.c"),
        decomp::decompile(bin, funcs, &Default::default()),
    )
    .unwrap();
    std::fs::write(format!("{out_dir}/deobf.txt"), output::report_text(&report)).unwrap();
    println!("written to {out_dir}/: info.txt disasm.txt disasm.json decomp.c deobf.txt");
}

fn out(s: &str) {
    use std::io::Write;
    let stdout = std::io::stdout();
    let mut lock = stdout.lock();
    if lock.write_all(s.as_bytes()).is_err() {
        exit(0);
    }
}

fn main() {
    let worker = std::thread::Builder::new()
        .stack_size(512 * 1024 * 1024)
        .spawn(run_main)
        .unwrap_or_else(|e| {
            eprintln!("error: cannot start worker thread: {e}");
            exit(2);
        });
    match worker.join() {
        Ok(()) => {}
        Err(_) => exit(101),
    }
}

fn run_main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.is_empty() {
        eprintln!("resolvo {}", resolvo::VERSION);
        eprintln!("{}", usage());
        exit(1);
    }
    match args[0].as_str() {
        "--version" | "-V" => println!("resolvo {}", resolvo::VERSION),
        "--help" | "-h" => println!("{}", usage()),
        cmd => {
            let rest = &args[1..];
            let parsed = match parse_args(rest) {
                Ok(a) => a,
                Err(e) => {
                    eprintln!("error: {e}");
                    exit(1);
                }
            };
            if parsed.positional.is_empty() {
                eprintln!("error: missing input file\n{}", usage());
                exit(1);
            }
            let file = parsed.positional[0].clone();
            let bin = load(&file, &parsed.flags);
            match cmd {
                "info" => run_info(&bin),
                "disasm" => run_disasm(&bin, &parsed.flags),
                "decomp" => run_decomp(&bin, &parsed.flags),
                "deobf" => run_deobf(&bin, &parsed.flags),
                "all" => run_all(&bin, &parsed.flags),
                other => {
                    eprintln!("error: unknown command {other}\n{}", usage());
                    exit(1);
                }
            }
        }
    }
}
