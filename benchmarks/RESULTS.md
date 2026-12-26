# Results

Written by `python3 benchmarks/run.py --write`. [README.md](README.md) explains the columns and the causes.

Measured on 2026-12-26 with compiler commit `9549116`. Fastest of 10 runs, including process start.

- Linux x86_64, 4 cores, Intel(R) Xeon(R) Processor @ 2.10GHz
- Ubuntu clang version 18.1.3 (1ubuntu1)
- go version go1.27.5 linux/amd64
- rustc 1.97.0 (2d8144b78 2026-07-07)

## Time

| Program | What it does | Tautic | Go | Rust | Tautic, usual | Go, usual | Rust, usual |
|---|---|--:|--:|--:|--:|--:|--:|
| [fib](programs/fib) | Recursive calls | 0.62 s | 0.60 s | 0.35 s |  |  |  |
| [collatz](programs/collatz) | Integer division in a loop | 0.58 s | 0.63 s | 0.39 s |  |  |  |
| [primes](programs/primes) | Remainders in a loop | 0.69 s | 1.13 s | 0.68 s |  |  |  |
| [mandelbrot](programs/mandelbrot) | Fixed-point multiplication | 0.35 s | 0.38 s | 0.32 s |  |  |  |
| [factorial](programs/factorial) | Integers with 77,000 digits | 94.8 ms | 43.0 ms | 38.7 ms |  |  |  |
| [binarytrees](programs/binarytrees) | Allocating and freeing trees | 0.57 s | 0.78 s | 0.77 s |  |  |  |
| [treeinsert](programs/treeinsert) | Insertion into a search tree | 0.24 s | 0.22 s | 0.26 s | 48.6 ms | 67.9 ms | 37.1 ms |
| [listsort](programs/listsort) | Merge sort | 0.42 s | 0.23 s | 0.37 s | 17.8 ms | 94.1 ms | 21.2 ms |
| [listpipe](programs/listpipe) | map, filter and sum | 0.30 s | 0.59 s | 0.41 s | 8.3 ms | 8.6 ms | 8.9 ms |
| [queens](programs/queens) | Backtracking | 0.27 s | 0.15 s | 0.17 s |  |  |  |
| [interpreter](programs/interpreter) | Evaluating a syntax tree | 0.71 s | 0.38 s | 0.74 s |  |  |  |
| [matmul](programs/matmul) | Matrix product | 0.30 s | 64.6 ms | 0.46 s | 65.2 ms | 25.5 ms | 19.4 ms |
| [nbody](programs/nbody) | Floating point numbers in records | 0.31 s | 0.29 s | 0.12 s |  | 0.19 s | 91.4 ms |
| [spectral](programs/spectral) | Floating point numbers in arrays | 0.25 s | 0.13 s | 0.13 s |  |  |  |
| [sieve](programs/sieve) | Updating flags by index | 0.76 s | 0.85 s | 1.01 s | 8.3 ms | 5.1 ms | 3.9 ms |
| [strbuild](programs/strbuild) | Appending to a string | 4.5 ms | 1.62 s | 3.5 ms |  | 4.9 ms |  |
| [linesum](programs/linesum) | Reading a file line by line | 89.1 ms | 36.4 ms | 53.2 ms |  |  |  |
| [wordcount](programs/wordcount) | Counting the words of a file | 33.2 ms | 28.3 ms | 17.8 ms | 5.6 ms | 3.3 ms | 2.4 ms |
| **Tautic relative to this column** | geometric mean | | **0.91×** | **1.25×** |  | **1.18×** | **1.52×** |
| **Tautic relative to this column** | without strbuild | | **1.28×** | **1.25×** |  | **1.19×** | **1.54×** |

The same-structure Go version of `strbuild` copies the whole string at every step and Tautic does not. That one program lowers the first mean a lot, so the second row leaves it out.

With the median run instead of the fastest, the first row is 0.92×, 1.25×, 1.18×, 1.52×.

Times below 10 ms are mostly process start, so the real gap there is larger than the ratio.

## Peak memory

| Program | What it does | Tautic | Go | Rust | Tautic, usual | Go, usual | Rust, usual |
|---|---|--:|--:|--:|--:|--:|--:|
| [fib](programs/fib) | Recursive calls | 1.6 MB | 2.0 MB | 2.3 MB |  |  |  |
| [collatz](programs/collatz) | Integer division in a loop | 1.7 MB | 2.0 MB | 2.2 MB |  |  |  |
| [primes](programs/primes) | Remainders in a loop | 1.7 MB | 1.9 MB | 2.2 MB |  |  |  |
| [mandelbrot](programs/mandelbrot) | Fixed-point multiplication | 1.7 MB | 2.0 MB | 2.3 MB |  |  |  |
| [factorial](programs/factorial) | Integers with 77,000 digits | 3.0 MB | 7.4 MB | 3.2 MB |  |  |  |
| [binarytrees](programs/binarytrees) | Allocating and freeing trees | 17.6 MB | 26.7 MB | 23.2 MB |  |  |  |
| [treeinsert](programs/treeinsert) | Insertion into a search tree | 16.0 MB | 13.8 MB | 16.3 MB | 16.6 MB | 16.2 MB | 9.3 MB |
| [listsort](programs/listsort) | Merge sort | 50.2 MB | 10.8 MB | 18.3 MB | 9.6 MB | 16.6 MB | 10.2 MB |
| [listpipe](programs/listpipe) | map, filter and sum | 13.8 MB | 29.7 MB | 18.3 MB | 1.7 MB | 2.0 MB | 2.3 MB |
| [queens](programs/queens) | Backtracking | 1.7 MB | 7.1 MB | 2.2 MB |  |  |  |
| [interpreter](programs/interpreter) | Evaluating a syntax tree | 1.7 MB | 2.0 MB | 2.3 MB |  |  |  |
| [matmul](programs/matmul) | Matrix product | 6.0 MB | 6.8 MB | 8.0 MB | 3.7 MB | 4.5 MB | 4.2 MB |
| [nbody](programs/nbody) | Floating point numbers in records | 1.8 MB | 8.2 MB | 2.3 MB |  | 2.1 MB | 2.3 MB |
| [spectral](programs/spectral) | Floating point numbers in arrays | 2.0 MB | 2.4 MB | 2.3 MB |  |  |  |
| [sieve](programs/sieve) | Updating flags by index | 44.2 MB | 56.5 MB | 69.3 MB | 2.6 MB | 3.0 MB | 3.1 MB |
| [strbuild](programs/strbuild) | Appending to a string | 2.3 MB | 23.1 MB | 2.7 MB |  | 4.1 MB |  |
| [linesum](programs/linesum) | Reading a file line by line | 1.7 MB | 2.1 MB | 2.3 MB |  |  |  |
| [wordcount](programs/wordcount) | Counting the words of a file | 2.0 MB | 2.2 MB | 2.4 MB | 2.8 MB | 2.8 MB | 2.4 MB |
| **Tautic relative to this column** | geometric mean | | **0.67×** | **0.85×** |  | **0.73×** | **0.86×** |
| **Tautic relative to this column** | without strbuild | | **0.75×** | **0.85×** |  | **0.74×** | **0.86×** |
