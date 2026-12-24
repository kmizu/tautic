# Results

Written by `python3 benchmarks/run.py --write`. [README.md](README.md) explains the columns and the causes.

Measured on 2026-12-24 with compiler commit `01f2a72`. Fastest of 10 runs, including process start.

- Linux x86_64, 4 cores, Intel(R) Xeon(R) Processor @ 2.80GHz
- Ubuntu clang version 18.1.3 (1ubuntu1)
- go version go1.27.5 linux/amd64
- rustc 1.97.0 (2d8144b78 2026-07-07)

## Time

| Program | What it does | Tautic | Go | Rust | Go, usual | Rust, usual |
|---|---|--:|--:|--:|--:|--:|
| [fib](programs/fib) | Recursive calls | 0.56 s | 0.57 s | 0.30 s |  |  |
| [collatz](programs/collatz) | Integer division in a loop | 0.99 s | 0.54 s | 0.30 s |  |  |
| [primes](programs/primes) | Remainders in a loop | 0.93 s | 0.98 s | 0.59 s |  |  |
| [mandelbrot](programs/mandelbrot) | Fixed-point multiplication | 0.69 s | 0.35 s | 0.29 s |  |  |
| [factorial](programs/factorial) | Integers with 77,000 digits | 0.16 s | 45.4 ms | 38.5 ms |  |  |
| [binarytrees](programs/binarytrees) | Allocating and freeing trees | 0.52 s | 1.25 s | 0.71 s |  |  |
| [treeinsert](programs/treeinsert) | Insertion into a search tree | 0.37 s | 0.31 s | 0.41 s | 0.10 s | 45.9 ms |
| [listsort](programs/listsort) | Merge sort | 0.68 s | 0.45 s | 0.67 s | 69.1 ms | 21.2 ms |
| [listpipe](programs/listpipe) | map, filter and sum | 0.70 s | 0.76 s | 1.03 s | 10.9 ms | 9.7 ms |
| [queens](programs/queens) | Backtracking | 0.33 s | 0.14 s | 0.15 s |  |  |
| [interpreter](programs/interpreter) | Evaluating a syntax tree | 0.63 s | 0.31 s | 0.63 s |  |  |
| [matmul](programs/matmul) | Matrix product | 0.32 s | 66.8 ms | 0.49 s | 25.5 ms | 18.7 ms |
| [sieve](programs/sieve) | Updating flags by index | 0.70 s | 0.66 s | 0.73 s | 4.3 ms | 3.5 ms |
| [strbuild](programs/strbuild) | Appending to a string | 4.3 ms | 1.97 s | 3.7 ms | 4.4 ms |  |
| [linesum](programs/linesum) | Reading a file line by line | 89.5 ms | 37.2 ms | 52.3 ms |  |  |
| [wordcount](programs/wordcount) | Counting the words of a file | 40.5 ms | 33.0 ms | 18.2 ms | 4.5 ms | 3.0 ms |
| **Tautic relative to this column** | geometric mean | | **1.02×** | **1.42×** | **3.86×** | **5.18×** |
| **Tautic relative to this column** | without strbuild | | **1.53×** | **1.44×** | **4.23×** | **5.73×** |

The same-structure Go version of `strbuild` copies the whole string at every step and Tautic does not. That one program lowers the first mean a lot, so the second row leaves it out.

With the median run instead of the fastest, the first row is 1.02×, 1.38×, 3.72×, 5.29×.

Times below 10 ms are mostly process start, so the real gap there is larger than the ratio.

## Peak memory

| Program | What it does | Tautic | Go | Rust | Go, usual | Rust, usual |
|---|---|--:|--:|--:|--:|--:|
| [fib](programs/fib) | Recursive calls | 1.5 MB | 2.0 MB | 2.3 MB |  |  |
| [collatz](programs/collatz) | Integer division in a loop | 1.5 MB | 2.0 MB | 2.3 MB |  |  |
| [primes](programs/primes) | Remainders in a loop | 1.5 MB | 2.0 MB | 2.3 MB |  |  |
| [mandelbrot](programs/mandelbrot) | Fixed-point multiplication | 1.6 MB | 2.1 MB | 2.2 MB |  |  |
| [factorial](programs/factorial) | Integers with 77,000 digits | 2.8 MB | 7.3 MB | 3.1 MB |  |  |
| [binarytrees](programs/binarytrees) | Allocating and freeing trees | 17.4 MB | 28.1 MB | 23.1 MB |  |  |
| [treeinsert](programs/treeinsert) | Insertion into a search tree | 15.8 MB | 13.9 MB | 16.4 MB | 16.3 MB | 9.2 MB |
| [listsort](programs/listsort) | Merge sort | 50.0 MB | 10.9 MB | 18.3 MB | 16.8 MB | 10.2 MB |
| [listpipe](programs/listpipe) | map, filter and sum | 13.6 MB | 30.0 MB | 18.3 MB | 2.0 MB | 2.2 MB |
| [queens](programs/queens) | Backtracking | 1.5 MB | 7.3 MB | 2.2 MB |  |  |
| [interpreter](programs/interpreter) | Evaluating a syntax tree | 1.6 MB | 2.0 MB | 2.2 MB |  |  |
| [matmul](programs/matmul) | Matrix product | 5.8 MB | 6.8 MB | 8.1 MB | 4.6 MB | 4.2 MB |
| [sieve](programs/sieve) | Updating flags by index | 44.0 MB | 56.6 MB | 69.4 MB | 3.2 MB | 3.1 MB |
| [strbuild](programs/strbuild) | Appending to a string | 2.3 MB | 41.4 MB | 2.8 MB | 4.2 MB |  |
| [linesum](programs/linesum) | Reading a file line by line | 1.6 MB | 2.1 MB | 2.3 MB |  |  |
| [wordcount](programs/wordcount) | Counting the words of a file | 2.0 MB | 2.5 MB | 2.4 MB | 2.8 MB | 2.4 MB |
| **Tautic relative to this column** | geometric mean | | **0.63×** | **0.80×** | **1.01×** | **1.24×** |
| **Tautic relative to this column** | without strbuild | | **0.74×** | **0.80×** | **1.05×** | **1.28×** |
