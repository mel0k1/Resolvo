use std::env;
use std::process::exit;

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        eprintln!("resolvo {}", env!("CARGO_PKG_VERSION"));
        eprintln!("usage: resolvo <info|disasm|decomp|deobf|all> <file> [options]");
        exit(1);
    }
    match args[1].as_str() {
        "--version" | "-V" => println!("resolvo {}", env!("CARGO_PKG_VERSION")),
        "--help" | "-h" => {
            eprintln!("usage: resolvo <info|disasm|decomp|deobf|all> <file> [options]");
        }
        cmd => {
            eprintln!("unknown command: {cmd}");
            exit(1);
        }
    }
}
