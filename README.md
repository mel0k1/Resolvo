# Resolvo

[![ci](https://github.com/mel0k1/Resolvo/actions/workflows/ci.yml/badge.svg)](https://github.com/mel0k1/Resolvo/actions/workflows/ci.yml)

Static analysis tool for x86-64 binaries: disassembler, decompiler and deobfuscator in one CLI.

Resolvo reads PE32+ and ELF64 images as well as flat raw files, decodes machine code with a built-in x86-64 decoder, discovers functions and their control flow graphs by recursive descent, lifts instructions into an intermediate representation with exact sub-register semantics and symbolic flags, and emits pseudo-C. Deobfuscation passes run on the CFG and IR before code generation, so the decompiler prints the cleaned-up program rather than the obfuscated one.

The analysis core (IR, lifter, dataflow, structurer, deobfuscator) is implemented in this repository and covered by tests. Three crates are used where they are stronger than anything hand-rolled: `goblin` for robust PE/ELF parsing with symbol and import recovery, `iced-x86` for complete Intel-syntax disassembly listings, and `petgraph` for dominator computations in the structurer. An optional fourth, `unicorn-engine`, is behind the `emul` feature and adds an emulation pass: blocks without calls are emulated in the unicorn VM and conditional branches that always resolve the same way are folded into direct gotos, which strips opaque predicates that survive constant folding.

## Features

- Input formats: PE32+ (`.exe` / `.dll`), ELF64 (executables and shared objects), raw files with an explicit base address
- Built-in x86-64 decoder: legacy and REX prefixes, ModRM/SIB addressing, RIP-relative operands, the common integer ISA (moves, ALU, shifts, multiplies, divides, stack ops, branches, calls, setcc/cmovcc, bit tests, string instructions, `endbr64`), SSE vector copies and FP arithmetic (`movss`/`movsd`/`movaps`/`movups`/`movapd`/`movupd` lifted as opaque vector values, `pxor`/`xorps` zeroing, scalar add/mul/sub/div decoded), unknown opcodes never abort analysis
- Function discovery from the entry point, symbol tables, exports and call targets; imported functions are named through their GOT/IAT slots and PLT stubs, so decompiled code shows `printf()` instead of a stub address; indirect jumps are resolved through jump-table detection
- IR with exact sub-register semantics (writes to `eax` clear the upper half of `rax`, writes to `al` merge into it) and symbolic flag registers; a refinement pass turns `cmp`/`test` plus `jcc` sequences into real C conditions
- Dataflow analyses: constant propagation and folding, copy propagation, dead code elimination, algebraic simplification (including a set of mixed boolean-arithmetic identities used by obfuscators)
- Control flow structuring: if/else chains, while and do-while loops, switch over jump tables, gotos only as a last resort, always complete output
- Light type recovery: argument and return types from register usage, integer widths from instruction sizes, signedness from signed operations and comparisons, pointers from address computations
- Deobfuscation passes: junk and dead-code removal, opaque predicate folding, jump threading, control-flow unflattening (state-machine dispatchers), single-byte XOR string decoding, stack string recovery
- Output: complete Intel-syntax assembly listings (iced-x86) with addresses and raw bytes, pseudo-C, JSON for scripting

## Build

```sh
cargo build --release
```

A stable Rust toolchain (1.74 or newer) is the only requirement. The default build has no external requirements; the `emul` feature additionally needs `cmake`, `libclang` and a C toolchain because it builds the unicorn VM.

## Usage

```
resolvo info   <file>
resolvo disasm <file> [--start <addr>] [--len <bytes>] [--json]
resolvo decomp <file> [--func <name|addr>] [--raw]
resolvo deobf  <file> [--passes <a,b,c>] [--asm] [--json]
resolvo all    <file> [--out <dir>]
resolvo disasm <file> --base <addr>
```

- `info` prints format, architecture, image base, entry point, sections and symbols.
- `disasm` prints decoded instructions for discovered functions; `--start`/`--len` disassemble an explicit byte window instead; `--base` sets the load address for raw files.
- `decomp` prints pseudo-C for every discovered function (or one function via `--func`). Deobfuscation passes run first unless `--raw` is given.
- `deobf` prints the report of every applied pass; `--asm` shows the assembly listing next to it, `--json` gives the machine-readable report.
- `all` runs the full pipeline and writes `info.txt`, `disasm.txt`, `disasm.json`, `decomp.c` and `deobf.txt` into the output directory.

## How it works

1. **Loader** parses the container (PE32+ / ELF64 / raw) and exposes sections, the entry point and symbols.
2. **Decoder** turns bytes into instructions; it never crashes on unknown bytes and resynchronizes after them.
3. **Explorer** builds functions and basic blocks by recursive descent and collects call targets.
4. **Lifter** converts instructions into IR statements: register writes, memory stores, branches, calls, with flags represented symbolically.
5. **Analyses** propagate constants, fold them, remove dead code and simplify algebraic idioms.
6. **Deobfuscator** runs its passes on the CFG and IR: junk removal, opaque predicate folding, unflattening, string recovery.
7. **Structurer** classifies regions into if/else, loops and switches, falling back to gotos.
8. **Printer** emits assembly, pseudo-C or JSON.

## Deobfuscation passes

| Pass | What it removes |
| --- | --- |
| `junk` | NOP sleds, `endbr64` noise, unreachable blocks, dead register writes |
| `opaque` | branches on constant or provably-fixed conditions, `cmp reg, reg`-style idioms |
| `constprop` | constants hidden behind copies and arithmetic chains |
| `threads` | redundant jumps and empty single-successor blocks |
| `unflat` | state-machine dispatchers replaced by real edges between case blocks |
| `strings` | single-byte XOR-encoded strings in data sections and stack-constructed strings, scored and ranked to keep the report readable |

## Limitations

- x86-64 only; no AVX, no privileged instructions, no 16/32-bit address modes.
- Floating point and full SSE are decoded as opaque data movements; no FP IR.
- Indirect calls and data-driven control flow are resolved heuristically, not symbolically.
- Structuring falls back to gotos on irreducible graphs; output is correct, not always pretty.
- No emulator in the default build: deobfuscation is static only; the optional `emul` feature folds deterministic branches through the unicorn VM, one call-free block at a time.

## Development

```sh
cargo test
```

Unit tests cover the decoder against hand-assembled encodings, the loaders against minimal crafted images, the lifter against sub-register and flag semantics, and the structurer against CFG patterns. Integration tests run the whole pipeline on bytes assembled in code. An acceptance corpus compiles small C functions with gcc at -O0 and -O2 and checks the structured decompiled output (loops, branches, returns) whenever a compiler is available.

Development plans and priorities live in [ROADMAP.md](ROADMAP.md).

## License

Apache-2.0. See [LICENSE](LICENSE).
