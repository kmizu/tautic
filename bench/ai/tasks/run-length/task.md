Write `Solution.taut` with run-length encoding of integers:

- `case class Run(value: BigInt, extra: BigUInt)`, which stands for `extra + 1` copies of `value`.
- `def encode(xs: List[BigInt]): List[Run]`, which joins neighbouring equal values into one run.
- `def decode(runs: List[Run]): List[BigInt]`
- `property roundTrip(xs: List[BigInt]): decode(encode(xs)) === xs`, proved.
