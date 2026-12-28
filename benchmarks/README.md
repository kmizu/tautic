# Benchmarks against Go and Rust

[日本語](README.ja.md) · [Results](RESULTS.md)

Sixteen programs written in Tautic, Go and Rust. A script builds them, checks that all versions print the same result, and measures time and peak memory.

```bash
python3 benchmarks/run.py                      # all programs, ten runs each, about six minutes
python3 benchmarks/run.py --only fib,sieve --runs 3
python3 benchmarks/run.py --check              # small inputs, compare the output only
python3 benchmarks/run.py --write              # also update RESULTS.md and results.json
python3 benchmarks/run.py --guard              # fail if Tautic got much slower or larger than on origin/main
```

Every pull request runs `--guard`. It builds the programs with the compiler of the pull request and with the one before it, and measures both on the same machine. It fails if one program needs more than 1.3 times the CPU time or 1.2 times the memory. Programs whose executable did not change are not measured. If a loss is intended, measure with `--write` and commit the new results: then losses of single programs are only printed.

Many small losses would pass this comparison. So `--guard` also compares the mean of all programs, relative to Go and Rust, with `results.json`: at most 1.25 times for time and 1.1 times for memory. It uses only the mean, because the ratio of a single program depends on the processor. One machine in CI showed 2.3 times the recorded ratio for `listpipe` on a commit that only added TLS servers. Memory is compared with Rust alone, because the peak of a Go program depends on when its collector runs. The mean cannot fail a change whose executables are all the same as before.

It needs Python 3.9, JDK 25, clang 15, Go 1.22 and Rust 1.85, or later versions of them, on Linux or macOS. Cargo downloads `num-bigint` for the factorial program.

## What is compared

- **Go** and **Rust** use the same algorithm and data structure as the Tautic program, such as a linked list or a tree. Each is written the way that language does it, so Go and Rust change nodes in place.
- The **usual** columns solve the same task with what a programmer of that language would normally pick: arrays, hash maps, loops, string builders. They are empty where that is the same program or where the language offers nothing better.

The first comparison shows the quality of the generated code. The second shows what a user would notice today. The usual columns are compared with each other, and their geometric mean uses the only version where there is just one.

Other conditions:

- Compilers run with their normal release settings: `tautic compile`, `go build`, `cargo build --release`. Nothing is tuned for the machine.
- Tautic's `BigInt` never overflows. Go and Rust use 64-bit integers that wrap around, except in `factorial`, which needs large integers everywhere.
- The input comes from the command line, so no compiler can compute the result in advance.
- The languages take turns within each round. The tables show the fastest of ten runs for time, because other programs on the machine can only add to it, and the median for memory. RESULTS.md also gives the ratios for the median time.
- Times include process start, one to two milliseconds.

## Where Tautic is slower

The evidence is from 2026-12-24: the times in [RESULTS.md](RESULTS.md) and instruction counts by callgrind.

| Cause | Programs | Evidence |
|---|---|---|
| Every array element is a 64-bit word that may point to a large integer | matmul (usual) | Each read tests which of the two it is. The matrix product takes 3 times as long as in Go and Rust |
| Fields of data types and results of closures are not plain numbers | interpreter | 2.4 times the time of Go |
| Each multiplication of a large integer writes a new block | factorial | Go and Rust take about half the time |
| `foldLines` only carries a string, so the sum is printed and parsed for every line | linesum | 50% of the instructions converted between text and integers before the last change |
| A list cannot borrow its tail, so it is cloned | queens | Go and Rust share the tail |

Other integers are plain 64-bit numbers with an overflow check. When a result does not fit, the function continues with large integers.

`listsort` with a list needs more memory than in Go. The cause has not been traced.

## Earlier results

Time relative to Go and Rust, geometric mean of the same sixteen tasks:

| Compiler | Go | Rust | Go, usual | Rust, usual |
|---|--:|--:|--:|--:|
| `25c25ab`, first LLVM output | 3.01× | 4.14× | 11.37× | 14.76× |
| `01f2a72`, own allocator, reuse of nodes ([#11](https://github.com/tautic-lang/tautic/pull/11)) | 1.02× | 1.42× | 3.86× | 5.18× |
| Arrays and dictionaries ([#14](https://github.com/tautic-lang/tautic/pull/14)) | 0.98× | 1.36× | 1.92× | 2.60× |
| Plain 64-bit integers, sorting of arrays, `IntDict` | 0.85× | 1.15× | 1.16× | 1.46× |

The first row is a median of five runs, the others the fastest of ten. Tautic had no separate usual versions before arrays were added. One of them, `listpipe`, is a plain loop that needs no new feature. Without it, the usual columns of that row would be 2.36× and 3.19×.

## What is not measured

Parallel programs, servers and build time are not covered. There is no check in CI that fails when a program becomes slower, because timings on shared machines vary too much. CI only runs `--check`.

## Adding a program

Create `programs/<name>/` with `<Name>.taut`, `<name>.go` and `<name>.rs`, plus `<Name>Std.taut`, `<name>_std.go` and `<name>_std.rs` if the usual solution differs. Add the Rust files to `Cargo.toml` and one line to `PROGRAMS` in `run.py`. Each program takes one argument and prints one line.
