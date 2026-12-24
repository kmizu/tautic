# Results

Written by `python3 benchmarks/run.py --write`. [README.md](README.md) explains the columns and the causes.

Measured on 2026-12-24 with compiler commit `25c25ab`. Median of 5 runs, including process start.

- Linux x86_64, 4 cores, Intel(R) Xeon(R) Processor @ 2.80GHz
- Ubuntu clang version 18.1.3 (1ubuntu1)
- go version go1.27.5 linux/amd64
- rustc 1.97.0 (2d8144b78 2026-07-07)

## Time

| Program | What it does | Tautic | Go | Rust | Go, usual | Rust, usual |
|---|---|--:|--:|--:|--:|--:|
| [fib](programs/fib) | Recursive calls | 1.07 s | 0.59 s | 0.30 s |  |  |
| [collatz](programs/collatz) | Integer division in a loop | 1.27 s | 0.54 s | 0.30 s |  |  |
| [primes](programs/primes) | Remainders in a loop | 0.98 s | 0.98 s | 0.60 s |  |  |
| [mandelbrot](programs/mandelbrot) | Fixed-point multiplication | 0.77 s | 0.35 s | 0.29 s |  |  |
| [factorial](programs/factorial) | Integers with 77,000 digits | 0.32 s | 44.0 ms | 38.9 ms |  |  |
| [binarytrees](programs/binarytrees) | Allocating and freeing trees | 1.42 s | 0.98 s | 0.69 s |  |  |
| [treeinsert](programs/treeinsert) | Insertion into a search tree | 0.97 s | 0.30 s | 0.38 s | 86.8 ms | 45.3 ms |
| [listsort](programs/listsort) | Merge sort | 1.86 s | 0.38 s | 0.60 s | 71.5 ms | 19.8 ms |
| [listpipe](programs/listpipe) | map, filter and sum | 1.36 s | 0.62 s | 0.93 s | 10.3 ms | 9.3 ms |
| [queens](programs/queens) | Backtracking | 0.51 s | 0.14 s | 0.15 s |  |  |
| [interpreter](programs/interpreter) | Evaluating a syntax tree | 0.85 s | 0.31 s | 0.63 s |  |  |
| [matmul](programs/matmul) | Matrix product | 0.44 s | 62.9 ms | 0.43 s | 24.6 ms | 18.1 ms |
| [sieve](programs/sieve) | Updating flags by index | 2.11 s | 0.66 s | 0.74 s | 4.5 ms | 3.9 ms |
| [strbuild](programs/strbuild) | Appending to a string | 0.24 s | 1.98 s | 3.8 ms | 4.2 ms |  |
| [linesum](programs/linesum) | Reading a file line by line | 0.29 s | 37.8 ms | 50.0 ms |  |  |
| [wordcount](programs/wordcount) | Counting the words of a file | 2.02 s | 31.3 ms | 16.6 ms | 3.6 ms | 2.9 ms |
| **Tautic relative to this column** | geometric mean | | **3.01×** | **4.14×** | **11.37×** | **14.76×** |

Times below 10 ms are mostly process start, so the real gap there is larger than the ratio.

## Peak memory

| Program | What it does | Tautic | Go | Rust | Go, usual | Rust, usual |
|---|---|--:|--:|--:|--:|--:|
| [fib](programs/fib) | Recursive calls | 1.6 MB | 2.1 MB | 2.3 MB |  |  |
| [collatz](programs/collatz) | Integer division in a loop | 1.6 MB | 2.2 MB | 2.2 MB |  |  |
| [primes](programs/primes) | Remainders in a loop | 1.6 MB | 2.1 MB | 2.3 MB |  |  |
| [mandelbrot](programs/mandelbrot) | Fixed-point multiplication | 1.6 MB | 2.0 MB | 2.2 MB |  |  |
| [factorial](programs/factorial) | Integers with 77,000 digits | 1.8 MB | 7.6 MB | 3.1 MB |  |  |
| [binarytrees](programs/binarytrees) | Allocating and freeing trees | 22.5 MB | 28.8 MB | 23.2 MB |  |  |
| [treeinsert](programs/treeinsert) | Insertion into a search tree | 22.9 MB | 14.0 MB | 16.4 MB | 16.3 MB | 9.3 MB |
| [listsort](programs/listsort) | Merge sort | 97.5 MB | 11.0 MB | 18.1 MB | 16.7 MB | 10.2 MB |
| [listpipe](programs/listpipe) | map, filter and sum | 41.5 MB | 31.3 MB | 18.1 MB | 2.0 MB | 2.2 MB |
| [queens](programs/queens) | Backtracking | 1.6 MB | 7.4 MB | 2.2 MB |  |  |
| [interpreter](programs/interpreter) | Evaluating a syntax tree | 1.6 MB | 2.1 MB | 2.3 MB |  |  |
| [matmul](programs/matmul) | Matrix product | 7.3 MB | 7.1 MB | 7.9 MB | 4.7 MB | 4.2 MB |
| [sieve](programs/sieve) | Updating flags by index | 68.7 MB | 56.8 MB | 69.4 MB | 3.1 MB | 3.1 MB |
| [strbuild](programs/strbuild) | Appending to a string | 2.5 MB | 45.9 MB | 2.8 MB | 4.3 MB |  |
| [linesum](programs/linesum) | Reading a file line by line | 1.7 MB | 2.1 MB | 2.2 MB |  |  |
| [wordcount](programs/wordcount) | Counting the words of a file | 2.1 MB | 2.5 MB | 2.4 MB | 2.8 MB | 2.4 MB |
| **Tautic relative to this column** | geometric mean | | **0.74×** | **0.97×** | **1.20×** | **1.50×** |
