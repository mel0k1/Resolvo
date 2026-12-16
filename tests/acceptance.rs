use resolvo::analysis::explore;
use resolvo::decomp;
use resolvo::ir::lift_function;
use resolvo::loader::Binary;
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::process::Command;

const CORPUS: &str = r#"
int add3(int a, int b, int c) { return a + b + c; }

int fib_iter(int n) {
    int a = 0;
    int b = 1;
    for (int i = 0; i < n; i++) {
        int t = a + b;
        a = b;
        b = t;
    }
    return a;
}

int max2(int a, int b) { return a > b ? a : b; }

double poly(double x) { return x * x + 3.0 * x + 1.5; }

double vec_sum(const double *xs, int n) {
    double s = 0.0;
    for (int i = 0; i < n; i++) s += xs[i];
    return s;
}
"#;

fn find_cc() -> Option<&'static str> {
    ["gcc", "clang", "cc"].into_iter().find(|c| {
        Command::new(c)
            .arg("--version")
            .output()
            .is_ok_and(|o| o.status.success())
    })
}

fn build_shared(cc: &str, opt: &str, dir: &Path) -> PathBuf {
    let src = dir.join("corpus.c");
    let so = dir.join(format!("corpus_{opt}.so"));
    std::fs::write(&src, CORPUS).unwrap();
    let out = Command::new(cc)
        .args(["-shared", "-fPIC", opt, "-o"])
        .arg(&so)
        .arg(&src)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "compiler failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    so
}

fn decompile_bin(path: &Path) -> String {
    let bin = Binary::load(path.to_str().unwrap(), 0).expect("load shared object");
    let prog = explore(&bin);
    assert!(!prog.funcs.is_empty(), "no functions discovered");
    let mut names: HashMap<u64, String> = HashMap::new();
    for s in &bin.symbols {
        names.insert(s.addr, s.name.clone());
    }
    let mut funcs: Vec<resolvo::ir::IRFunction> = prog.funcs.iter().map(lift_function).collect();
    for f in &mut funcs {
        f.has_ret = decomp::types::signature(f).ret;
        decomp::types::ret_with_ext_calls(f, &names);
        decomp::run_passes(f);
    }
    decomp::decompile(&bin, funcs, &Default::default())
}

fn section(text: &str, name: &str) -> String {
    let mut search = 0;
    while let Some(pos) = text[search..].find(name) {
        let abs = search + pos;
        let line_start = text[..abs].rfind('\n').map(|i| i + 1).unwrap_or(0);
        let line_end = text[abs..]
            .find('\n')
            .map(|i| abs + i)
            .unwrap_or(text.len());
        if text[line_start..line_end].contains('{') {
            let rest = &text[line_start..];
            let end = rest.find("\n}\n").map(|e| e + 3).unwrap_or(rest.len());
            return rest[..end].to_string();
        }
        search = abs + name.len();
    }
    panic!("function {name} missing from output");
}

fn bad_dump(path: &Path) -> String {
    let bin = match Binary::load(path.to_str().unwrap(), 0) {
        Ok(b) => b,
        Err(e) => return format!("reload failed: {e}"),
    };
    let prog = explore(&bin);
    resolvo::output::asm_listing(&bin, &prog)
        .lines()
        .filter(|l| l.contains("(bad)"))
        .take(8)
        .collect::<Vec<_>>()
        .join("\n")
}

fn run_corpus(opt: &str) {
    let cc = match find_cc() {
        Some(c) => c,
        None => {
            eprintln!("skipping: no C compiler on PATH");
            return;
        }
    };
    let dir = std::env::temp_dir().join(format!("resolvo_corpus_{opt}"));
    std::fs::create_dir_all(&dir).unwrap();
    let so = build_shared(cc, opt, &dir);
    let text = decompile_bin(&so);

    for name in ["add3", "fib_iter", "max2", "poly", "vec_sum"] {
        assert!(
            text.contains(name),
            "{opt}: {name} missing from decompiled output"
        );
    }

    let add = section(&text, "add3");
    assert!(add.contains("return"), "{opt}: add3 has no return");

    let fib = section(&text, "fib_iter");
    assert!(
        fib.contains("while") || fib.contains("for") || fib.contains("goto"),
        "{opt}: fib_iter loop not structured: {fib}"
    );

    let mx = section(&text, "max2");
    assert!(
        mx.contains("if") || mx.contains("?"),
        "{opt}: max2 branch not structured: {mx}"
    );

    let vs = section(&text, "vec_sum");
    assert!(
        vs.contains("while") || vs.contains("for") || vs.contains("goto"),
        "{opt}: vec_sum loop not structured: {vs}\n\nbad insns:\n{}",
        bad_dump(&so)
    );

    let poly = section(&text, "poly");
    assert!(poly.contains("return"), "{opt}: poly has no return");
    std::fs::remove_dir_all(&dir).ok();
}

#[test]
fn corpus_o0() {
    run_corpus("-O0");
}

#[test]
fn corpus_o2() {
    run_corpus("-O2");
}
