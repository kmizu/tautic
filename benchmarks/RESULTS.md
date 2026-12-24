# Results

Written by `python3 benchmarks/run.py --write`. [README.md](README.md) explains the columns and the causes.

Measured on 2026-12-24 with compiler commit `b9b0f2a`. Fastest of 10 runs, including process start.

- Linux x86_64, 4 cores, Intel(R) Xeon(R) Processor @ 2.80GHz
- Ubuntu clang version 18.1.3 (1ubuntu1)
- go version go1.27.5 linux/amd64
- rustc 1.97.0 (2d8144b78 2026-07-07)

## Time

| Program | What it does | Tautic | Go | Rust | Tautic, usual | Go, usual | Rust, usual |
|---|---|--:|--:|--:|--:|--:|--:|
| [fib](programs/fib) | Recursive calls | 0.55 s | 0.57 s | 0.30 s |  |  |  |
| [collatz](programs/collatz) | Integer division in a loop | 0.99 s | 0.54 s | 0.30 s |  |  |  |
| [primes](programs/primes) | Remainders in a loop | 1.03 s | 0.98 s | 0.59 s |  |  |  |
| [mandelbrot](programs/mandelbrot) | Fixed-point multiplication | 0.69 s | 0.34 s | 0.29 s |  |  |  |
| [factorial](programs/factorial) | Integers with 77,000 digits | 0.16 s | 43.4 ms | 38.3 ms |  |  |  |
| [binarytrees](programs/binarytrees) | Allocating and freeing trees | 0.50 s | 1.18 s | 0.68 s |  |  |  |
| [treeinsert](programs/treeinsert) | Insertion into a search tree | 0.37 s | 0.32 s | 0.42 s | 0.22 s | 97.0 ms | 50.6 ms |
| [listsort](programs/listsort) | Merge sort | 0.59 s | 0.41 s | 0.60 s |  | 70.1 ms | 20.3 ms |
| [listpipe](programs/listpipe) | map, filter and sum | 0.52 s | 0.80 s | 0.88 s | 19.5 ms | 11.5 ms | 9.4 ms |
| [queens](programs/queens) | Backtracking | 0.28 s | 0.15 s | 0.15 s |  |  |  |
| [interpreter](programs/interpreter) | Evaluating a syntax tree | 0.61 s | 0.32 s | 0.63 s |  |  |  |
| [matmul](programs/matmul) | Matrix product | 0.35 s | 64.7 ms | 0.68 s | 0.15 s | 25.4 ms | 18.7 ms |
| [sieve](programs/sieve) | Updating flags by index | 0.72 s | 0.66 s | 0.74 s | 14.1 ms | 4.7 ms | 3.7 ms |
| [strbuild](programs/strbuild) | Appending to a string | 4.4 ms | 2.19 s | 4.2 ms |  | 5.2 ms |  |
| [linesum](programs/linesum) | Reading a file line by line | 91.3 ms | 36.2 ms | 49.8 ms |  |  |  |
| [wordcount](programs/wordcount) | Counting the words of a file | 32.6 ms | 29.2 ms | 16.3 ms | 4.9 ms | 3.5 ms | 2.5 ms |
| **Tautic relative to this column** | geometric mean | | **0.98×** | **1.36×** |  | **1.92×** | **2.60×** |
| **Tautic relative to this column** | without strbuild | | **1.48×** | **1.38×** |  | **2.03×** | **2.76×** |

The same-structure Go version of `strbuild` copies the whole string at every step and Tautic does not. That one program lowers the first mean a lot, so the second row leaves it out.

With the median run instead of the fastest, the first row is 1.04×, 1.31×, 2.05×, 2.74×.

Times below 10 ms are mostly process start, so the real gap there is larger than the ratio.

## Peak memory

| Program | What it does | Tautic | Go | Rust | Tautic, usual | Go, usual | Rust, usual |
|---|---|--:|--:|--:|--:|--:|--:|
| [fib](programs/fib) | Recursive calls | 1.6 MB | 2.0 MB | 2.2 MB |  |  |  |
| [collatz](programs/collatz) | Integer division in a loop | 1.6 MB | 2.1 MB | 2.2 MB |  |  |  |
| [primes](programs/primes) | Remainders in a loop | 1.6 MB | 2.0 MB | 2.2 MB |  |  |  |
| [mandelbrot](programs/mandelbrot) | Fixed-point multiplication | 1.6 MB | 2.1 MB | 2.2 MB |  |  |  |
| [factorial](programs/factorial) | Integers with 77,000 digits | 2.9 MB | 7.3 MB | 3.1 MB |  |  |  |
| [binarytrees](programs/binarytrees) | Allocating and freeing trees | 17.4 MB | 28.9 MB | 23.2 MB |  |  |  |
| [treeinsert](programs/treeinsert) | Insertion into a search tree | 15.9 MB | 14.0 MB | 16.3 MB | 27.3 MB | 16.4 MB | 9.2 MB |
| [listsort](programs/listsort) | Merge sort | 50.1 MB | 10.9 MB | 18.2 MB |  | 16.8 MB | 10.2 MB |
| [listpipe](programs/listpipe) | map, filter and sum | 13.6 MB | 29.8 MB | 18.2 MB | 1.6 MB | 2.1 MB | 2.2 MB |
| [queens](programs/queens) | Backtracking | 1.6 MB | 7.3 MB | 2.2 MB |  |  |  |
| [interpreter](programs/interpreter) | Evaluating a syntax tree | 1.6 MB | 2.0 MB | 2.2 MB |  |  |  |
| [matmul](programs/matmul) | Matrix product | 5.9 MB | 6.9 MB | 8.0 MB | 3.5 MB | 4.7 MB | 4.2 MB |
| [sieve](programs/sieve) | Updating flags by index | 44.0 MB | 56.6 MB | 69.2 MB | 9.8 MB | 3.1 MB | 3.1 MB |
| [strbuild](programs/strbuild) | Appending to a string | 2.3 MB | 41.2 MB | 2.7 MB |  | 4.3 MB |  |
| [linesum](programs/linesum) | Reading a file line by line | 1.7 MB | 2.1 MB | 2.2 MB |  |  |  |
| [wordcount](programs/wordcount) | Counting the words of a file | 2.0 MB | 2.5 MB | 2.4 MB | 2.8 MB | 2.9 MB | 2.4 MB |
| **Tautic relative to this column** | geometric mean | | **0.64×** | **0.82×** |  | **0.83×** | **1.04×** |
| **Tautic relative to this column** | without strbuild | | **0.75×** | **0.82×** |  | **0.85×** | **1.05×** |
