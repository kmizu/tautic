# Benchmarks against Go and Rust

[日本語](README.ja.md) · [Results](RESULTS.md)

Sixteen programs written in Tautic, Go and Rust. A script builds them, checks that all versions print the same result, and measures time and peak memory.

```bash
python3 benchmarks/run.py                      # all programs, ten runs each, about six minutes
python3 benchmarks/run.py --only fib,sieve --runs 3
python3 benchmarks/run.py --check              # small inputs, compare the output only
python3 benchmarks/run.py --write              # also update RESULTS.md and results.json
```

It needs Python 3.9, JDK 25, clang 15, Go 1.22 and Rust 1.85, or later versions of them, on Linux or macOS. Cargo downloads `num-bigint` for the factorial program.

## What is compared

- **Go** and **Rust** use the same algorithm and data structure as the Tautic program, such as a linked list or a tree. Each is written the way that language does it, so Go and Rust change nodes in place.
- The **usual** columns solve the same task with what a programmer of that language would normally pick: arrays, hash maps, loops, string builders. They are empty where that is the same program or where the language offers nothing better.

The first comparison shows the quality of the generated code. The second shows what a user would notice today. The usual columns are compared with each other, and their geometric mean uses the only version where there is just one.

Other conditions:

- Compilers run with their normal release settings: `tautic compile --backend llvm`, `go build`, `cargo build --release`. Nothing is tuned for the machine.
- Tautic's `BigInt` never overflows. Go and Rust use 64-bit integers that wrap around, except in `factorial`, which needs large integers everywhere.
- The input comes from the command line, so no compiler can compute the result in advance.
- The languages take turns within each round. The tables show the fastest of ten runs for time, because other programs on the machine can only add to it, and the median for memory. RESULTS.md also gives the ratios for the median time.
- Times include process start, one to two milliseconds.

## Where Tautic is slower

The evidence is from 2026-12-24: the times in [RESULTS.md](RESULTS.md), instruction counts by callgrind, and Rust built with overflow checks on the same kind of machine.

| Cause | Programs | Evidence |
|---|---|---|
| Every array element is a 64-bit word that may point to a large integer, and each access checks this and the bounds | matmul, sieve (usual) | The inner loop of the matrix product takes 86 instructions per element. A flag takes 8 bytes, against 1 in Go and Rust |
| No sorting for arrays | listsort | The usual column has to use the list, which takes 8 times as long as sorting a slice in Go |
| The keys of a dictionary are strings | treeinsert (usual) | 26% of the instructions print the integer keys |
| Integers check for overflow and for large values at every step | collatz, mandelbrot, fib | Rust with overflow checks takes 0.55, 0.31 and 0.48 s, against 0.99, 0.69 and 0.55 s in Tautic |
| Each multiplication of a large integer writes a new block | factorial | 79% of the instructions are in `taut_z_mul`. Go and Rust take about a quarter of the time |
| `foldLines` only carries a string, so the sum is printed and parsed for every line | linesum | 50% of the instructions convert between text and integers |
| A list cannot borrow its tail, so it is cloned | queens | Go and Rust share the tail. 32% of the instructions clone and free lists |

`listsort` needs 50 MB against 11 MB in Go. The cause has not been traced.

## Earlier results

Time relative to Go and Rust, geometric mean of the same sixteen tasks:

| Compiler | Go | Rust | Go, usual | Rust, usual |
|---|--:|--:|--:|--:|
| `25c25ab`, first LLVM output | 3.01× | 4.14× | 11.37× | 14.76× |
| `01f2a72`, own allocator, reuse of nodes ([#11](https://github.com/kmizu/tautic/pull/11)) | 1.02× | 1.42× | 3.86× | 5.18× |
| Arrays and dictionaries ([#14](https://github.com/kmizu/tautic/pull/14)) | 0.98× | 1.36× | 1.92× | 2.60× |

The first row is a median of five runs, the others the fastest of ten. Tautic had no separate usual versions before the last row. One of them, `listpipe`, is a plain loop that needs no new feature. Without it, the usual columns would be 2.36× and 3.19×.

## What is not measured

Floating point is missing because Tautic has none. Parallel programs, servers and build time are not covered. There is no check in CI that fails when a program becomes slower, because timings on shared machines vary too much. CI only runs `--check`.

## Adding a program

Create `programs/<name>/` with `<Name>.taut`, `<name>.go` and `<name>.rs`, plus `<Name>Std.taut`, `<name>_std.go` and `<name>_std.rs` if the usual solution differs. Add the Rust files to `Cargo.toml` and one line to `PROGRAMS` in `run.py`. Each program takes one argument and prints one line.
