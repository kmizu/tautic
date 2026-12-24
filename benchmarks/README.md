# Benchmarks against Go and Rust

[日本語](README.ja.md) · [Results](RESULTS.md)

Sixteen programs written in Tautic, Go and Rust. A script builds them, checks that all versions print the same result, and measures time and peak memory.

```bash
python3 benchmarks/run.py                      # all programs, five runs each, about four minutes
python3 benchmarks/run.py --only fib,sieve --runs 3
python3 benchmarks/run.py --check              # small inputs, compare the output only
python3 benchmarks/run.py --write              # also update RESULTS.md and results.json
```

It needs Python 3.9, JDK 25, clang 15, Go 1.22 and Rust 1.85, or later versions of them, on Linux or macOS. Cargo downloads `num-bigint` for the factorial program.

## What is compared

- **Go** and **Rust** use the same algorithm and data structure as the Tautic program, such as a linked list or a tree. Each is written the way that language does it, so Go and Rust change nodes in place.
- **Go, usual** and **Rust, usual** solve the same task with what a programmer would normally pick: arrays, hash maps, string builders. The column is empty where that is the same program.

The first comparison shows the quality of the generated code. The second shows what a user would notice today. The geometric mean of a "usual" column uses the only version where there is just one.

Other conditions:

- Compilers run with their normal release settings: `tautic compile --backend llvm`, `go build`, `cargo build --release`. Nothing is tuned for the machine.
- Tautic's `BigInt` never overflows. Go and Rust use 64-bit integers that wrap around, except in `factorial`, which needs large integers everywhere.
- The input comes from the command line, so no compiler can compute the result in advance.
- The languages take turns within each round. The tables show the median.
- Times include process start, one to two milliseconds.

## Why Tautic is slower

The figures below come from changing one thing and measuring again on the machine in [RESULTS.md](RESULTS.md) (2026-12-24), or from instruction counts by callgrind.

| Cause | Programs | Evidence |
|---|---|---|
| Every node goes through the C library's `malloc` and `free` | binarytrees, listsort, listpipe, matmul, sieve, queens, treeinsert, interpreter | With a simple free list per thread in the runtime: 1.44 → 0.55 s, 1.84 → 1.02 s, 1.45 → 0.90 s, 0.56 → 0.30 s, 2.06 → 1.31 s, 0.51 → 0.34 s, 0.95 → 0.66 s, 0.88 → 0.75 s |
| Updating a tree frees each node on the path and allocates a new one | treeinsert, sieve | Go and Rust write to the existing node |
| `merge`, `map` and `filter` call themselves before they build the result, so the stack grows with the list | listsort, listpipe | 98 MB for 500,000 elements, against 11 MB in Go |
| Integers check for overflow and for large values at every step | fib, collatz, mandelbrot | Rust with overflow checks takes 0.48, 0.55 and 0.31 s, against 0.30, 0.30 and 0.29 s without and 1.07, 1.27 and 0.77 s in Tautic |
| Large integers use 32-bit digits and a new block for each product | factorial | 73% of the instructions are in `taut_z_mul` |
| No arrays | sieve, matmul | A tree or a list takes their place, which costs a factor of more than 400 in `sieve` |
| No hash map, and strings cannot be ordered | wordcount | `StrMap` searches from the start |
| Taking the rest of a string copies it and counts its characters | wordcount | 70% of the instructions are in `taut_str_slice` and `taut_str_len` |
| Appending to a string copies it | strbuild | 86% of the instructions are in `memcpy`. Rust extends the string in place |
| `foldLines` only carries a string, so the sum is printed and parsed for every line | linesum | Reading with `getc_unlocked` instead of `fgetc` alone gives 0.30 → 0.19 s |
| A list cannot borrow its tail, so it is cloned | queens | Go and Rust share the tail |

## What is not measured

Floating point is missing because Tautic has none. Parallel programs, servers and build time are not covered. There is no check in CI that fails when a program becomes slower, because timings on shared machines vary too much. CI only runs `--check`.

## Adding a program

Create `programs/<name>/` with `<Name>.taut`, `<name>.go` and `<name>.rs`, plus `<name>_std.go` and `<name>_std.rs` if the usual solution differs. Add the Rust files to `Cargo.toml` and one line to `PROGRAMS` in `run.py`. Each program takes one argument and prints one line.
