# The kernel in Rust

`kernel` is the first part of Tautic's compiler to be rewritten in Rust. The compiler does not use it yet.
It checks the same declarations as the Scala kernel in `kernel/`, by the same rules.

## Layout

- A term is a record of 16 bytes in one array and refers to its parts by 32-bit numbers. Equal terms are stored once, so comparing two terms compares two numbers. Names of bound variables are not stored.
- A value lives in arrays that are emptied after each declaration. Arguments are computed when they are needed, and at most once.
- Types are values while a term is checked. The Scala kernel turns them into terms and back at each application.

## Comparing it with the Scala kernel

The Scala side writes questions and answers to a file, and the Rust kernel answers them again.
A difference in acceptance, inferred type, normal form or axioms is an error.

```bash
# What the tests of the Scala kernel ask
TAUTIC_KERNEL_TRACE=target/kernel-traces sbt kernel/test
# Every declaration of some files, and 8 wrong copies of each definition
sbt "Test/runMain tautic.kernel.KernelExport target/kernel-traces/stdlib.trace 8 $(echo stdlib/*.taut)"

cargo run --release --manifest-path rust/Cargo.toml -- --times target/kernel-traces/*.trace
```

CI does this for each pull request. A new rule needs a test in `kernel/src/test` that imports `Recorded.TypeChecker`, so that both kernels answer it.

Three differences are intended:

- The kernels may give different error codes for a term with more than one mistake.
- The Rust kernel ignores names of bound variables everywhere. The Scala kernel compares them in the parameters of types that are declared together, and when `==` compares two strings that are not known.
- Steps are counted differently. A trace shows how often the Scala kernel gave up, and it is an error if only the Rust kernel does.
