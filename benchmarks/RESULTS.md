# Results

Written by `python3 benchmarks/run.py --write`. [README.md](README.md) explains the columns and the causes.

Measured on 2026-12-24 with compiler commit `e0b85b4`. Fastest of 10 runs, including process start.

- Linux x86_64, 4 cores, Intel(R) Xeon(R) Processor @ 2.30GHz
- Ubuntu clang version 18.1.3 (1ubuntu1)
- go version go1.27.5 linux/amd64
- rustc 1.97.0 (2d8144b78 2026-07-07)

## Time

| Program | What it does | Tautic | Go | Rust | Tautic, usual | Go, usual | Rust, usual |
|---|---|--:|--:|--:|--:|--:|--:|
| [fib](programs/fib) | Recursive calls | 0.53 s | 0.42 s | 0.26 s |  |  |  |
| [collatz](programs/collatz) | Integer division in a loop | 0.42 s | 0.47 s | 0.31 s |  |  |  |
| [primes](programs/primes) | Remainders in a loop | 0.51 s | 0.84 s | 0.51 s |  |  |  |
| [mandelbrot](programs/mandelbrot) | Fixed-point multiplication | 0.25 s | 0.28 s | 0.24 s |  |  |  |
| [factorial](programs/factorial) | Integers with 77,000 digits | 71.4 ms | 34.1 ms | 29.3 ms |  |  |  |
| [binarytrees](programs/binarytrees) | Allocating and freeing trees | 0.40 s | 0.70 s | 0.57 s |  |  |  |
| [treeinsert](programs/treeinsert) | Insertion into a search tree | 0.23 s | 0.21 s | 0.27 s | 47.6 ms | 66.7 ms | 31.5 ms |
| [listsort](programs/listsort) | Merge sort | 0.37 s | 0.20 s | 0.35 s | 12.2 ms | 67.5 ms | 16.6 ms |
| [listpipe](programs/listpipe) | map, filter and sum | 0.25 s | 0.43 s | 0.34 s | 6.8 ms | 6.3 ms | 7.2 ms |
| [queens](programs/queens) | Backtracking | 0.20 s | 0.11 s | 0.12 s |  |  |  |
| [interpreter](programs/interpreter) | Evaluating a syntax tree | 0.53 s | 0.22 s | 0.49 s |  |  |  |
| [matmul](programs/matmul) | Matrix product | 0.20 s | 48.2 ms | 0.41 s | 46.7 ms | 16.3 ms | 14.8 ms |
| [sieve](programs/sieve) | Updating flags by index | 0.69 s | 0.74 s | 0.88 s | 11.1 ms | 3.5 ms | 3.0 ms |
| [strbuild](programs/strbuild) | Appending to a string | 3.2 ms | 1.46 s | 2.9 ms |  | 3.6 ms |  |
| [linesum](programs/linesum) | Reading a file line by line | 62.3 ms | 27.8 ms | 36.5 ms |  |  |  |
| [wordcount](programs/wordcount) | Counting the words of a file | 24.3 ms | 22.7 ms | 12.5 ms | 3.9 ms | 2.8 ms | 2.0 ms |
| **Tautic relative to this column** | geometric mean | | **0.85×** | **1.15×** |  | **1.16×** | **1.46×** |
| **Tautic relative to this column** | without strbuild | | **1.27×** | **1.15×** |  | **1.18×** | **1.49×** |

The same-structure Go version of `strbuild` copies the whole string at every step and Tautic does not. That one program lowers the first mean a lot, so the second row leaves it out.

With the median run instead of the fastest, the first row is 0.83×, 1.13×, 1.11×, 1.47×.

Times below 10 ms are mostly process start, so the real gap there is larger than the ratio.

## Peak memory

| Program | What it does | Tautic | Go | Rust | Tautic, usual | Go, usual | Rust, usual |
|---|---|--:|--:|--:|--:|--:|--:|
| [fib](programs/fib) | Recursive calls | 1.6 MB | 2.0 MB | 2.3 MB |  |  |  |
| [collatz](programs/collatz) | Integer division in a loop | 1.6 MB | 2.0 MB | 2.2 MB |  |  |  |
| [primes](programs/primes) | Remainders in a loop | 1.6 MB | 2.0 MB | 2.2 MB |  |  |  |
| [mandelbrot](programs/mandelbrot) | Fixed-point multiplication | 1.6 MB | 2.0 MB | 2.3 MB |  |  |  |
| [factorial](programs/factorial) | Integers with 77,000 digits | 2.9 MB | 7.1 MB | 3.2 MB |  |  |  |
| [binarytrees](programs/binarytrees) | Allocating and freeing trees | 17.5 MB | 26.4 MB | 23.2 MB |  |  |  |
| [treeinsert](programs/treeinsert) | Insertion into a search tree | 15.9 MB | 13.8 MB | 16.4 MB | 16.5 MB | 16.2 MB | 9.3 MB |
| [listsort](programs/listsort) | Merge sort | 50.1 MB | 10.8 MB | 18.3 MB | 9.5 MB | 16.7 MB | 10.2 MB |
| [listpipe](programs/listpipe) | map, filter and sum | 13.7 MB | 30.2 MB | 18.3 MB | 1.6 MB | 2.1 MB | 2.3 MB |
| [queens](programs/queens) | Backtracking | 1.6 MB | 7.3 MB | 2.3 MB |  |  |  |
| [interpreter](programs/interpreter) | Evaluating a syntax tree | 1.6 MB | 2.1 MB | 2.2 MB |  |  |  |
| [matmul](programs/matmul) | Matrix product | 5.9 MB | 6.8 MB | 8.0 MB | 3.6 MB | 4.5 MB | 4.2 MB |
| [sieve](programs/sieve) | Updating flags by index | 44.1 MB | 56.5 MB | 69.4 MB | 9.9 MB | 3.0 MB | 3.1 MB |
| [strbuild](programs/strbuild) | Appending to a string | 2.3 MB | 30.0 MB | 2.7 MB |  | 4.1 MB |  |
| [linesum](programs/linesum) | Reading a file line by line | 1.6 MB | 2.1 MB | 2.3 MB |  |  |  |
| [wordcount](programs/wordcount) | Counting the words of a file | 1.9 MB | 2.4 MB | 2.4 MB | 2.7 MB | 2.8 MB | 2.4 MB |
| **Tautic relative to this column** | geometric mean | | **0.67×** | **0.82×** |  | **0.75×** | **0.91×** |
| **Tautic relative to this column** | without strbuild | | **0.77×** | **0.82×** |  | **0.76×** | **0.91×** |
